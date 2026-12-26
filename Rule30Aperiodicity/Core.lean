module

public import Rule30Aperiodicity.Defs
public import Mathlib.Tactic

@[expose] public section

namespace Rule30

lemma left_boundary (t : ℕ) :
    state t (-(t : ℤ)) = true ∧
    ∀ i : ℤ, i < -(t : ℤ) → state t i = false := by
  induction t with
  | zero =>
    constructor
    · rfl
    · intro i hi
      change decide (i = 0) = false
      apply decide_eq_false
      omega
  | succ t ih =>
    have eval (i : ℤ) (hi : i ≤ -(t.succ : ℤ)) :
        state (t + 1) i = state t (i + 1) := by
      rw [state]
      unfold step
      rw [ih.2 (i - 1) (by omega), ih.2 i (by omega)]
      cases state t (i + 1) <;> rfl
    constructor
    · rw [eval _ (by omega),
          show -(t.succ : ℤ) + 1 = -(t : ℤ) by omega]
      exact ih.1
    · intro i hi
      rw [eval i (by omega)]
      exact ih.2 _ (by omega)

lemma westward (u v : ℕ) (i : ℤ) (k : ℕ)
    (h : ∀ r : ℕ, r ≤ k →
      state (u + r) i = state (v + r) i ∧
      state (u + r) (i + 1) = state (v + r) (i + 1)) :
    state u (i - (k : ℤ)) = state v (i - (k : ℤ)) := by
  induction k generalizing i with
  | zero =>
    simpa using (h 0 (by omega)).1
  | succ k ih =>
    rw [show i - (k.succ : ℤ) = i - 1 - (k : ℤ) by omega]
    apply ih
    intro r hr
    obtain ⟨a, b⟩ := h r (by omega)
    have e := (h (r + 1) (by omega)).1
    rw [← Nat.add_assoc u r 1, ← Nat.add_assoc v r 1,
        state (u + r + 1), state (v + r + 1)] at e
    unfold step at e
    rw [a, b] at e
    have cancel (x y z : Bool) :
        xor x z = xor y z → x = y := by
      cases x <;> cases y <;> cases z <;> decide
    constructor
    · exact cancel _ _ _ e
    · rw [show i - 1 + 1 = i by omega]
      exact a

lemma obstruction (u v : ℕ) (huv : u < v)
    (i : ℤ) (k : ℕ) (hk : i - (k : ℤ) = -(v : ℤ)) :
    ¬ ∀ r : ℕ, r ≤ k →
      state (u + r) i = state (v + r) i ∧
      state (u + r) (i + 1) = state (v + r) (i + 1) := by
  intro h
  have e := westward u v i k h
  rw [hk, (left_boundary v).1,
      (left_boundary u).2 _ (by omega)] at e
  contradiction

lemma repeat_shift (x : ℕ → Bool) (p N : ℕ)
    (h : ∀ t : ℕ, N ≤ t → x (t + p) = x t)
    (k t : ℕ) (ht : N ≤ t) :
    x (t + k * p) = x t := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc,
        h (t + k * p) (by omega), ih]

/-- Two distinct spatial columns cannot both be eventually periodic. -/
theorem two_columns_not_eventually_periodic (i j : ℤ) (hij : i < j) :
    ¬ ((∃ p : ℕ, 0 < p ∧ ∃ N : ℕ,
          ∀ t : ℕ, N ≤ t → state (t + p) i = state t i) ∧
       (∃ q : ℕ, 0 < q ∧ ∃ M : ℕ,
          ∀ t : ℕ, M ≤ t → state (t + q) j = state t j)) := by
  rintro ⟨⟨p, hp, N, hi⟩, ⟨q, hq, M, hj⟩⟩
  let L := N + M + (-i).toNat
  let T : ℕ → ℕ := fun a => L + a * (p * q)
  let X := Fin (j - i + 1).toNat → Bool
  let f : ℕ → X := fun a k => state (T a) (i + (k.val : ℤ))
  have ei (a r : ℕ) :
      state (T a + r) i = state (L + r) i := by
    rw [show T a + r = L + r + (a * q) * p by
      unfold T
      ring]
    exact repeat_shift (fun t => state t i) p N hi
      (a * q) (L + r) (by unfold L; omega)
  have ej (a r : ℕ) :
      state (T a + r) j = state (L + r) j := by
    rw [show T a + r = L + r + (a * p) * q by
      unfold T
      ring]
    exact repeat_shift (fun t => state t j) q M hj
      (a * p) (L + r) (by unfold L; omega)
  have le (a b : ℕ) (e : f a = f b) : T a ≤ T b := by
    have rows (r : ℕ) :
        ∀ x : ℤ, i ≤ x → x ≤ j →
          state (T a + r) x = state (T b + r) x := by
      induction r with
      | zero =>
        intro x hx hy
        have he := congrFun e
          (⟨(x - i).toNat, by omega⟩ : Fin (j - i + 1).toNat)
        change state (T a) (i + ((x - i).toNat : ℤ)) =
          state (T b) (i + ((x - i).toNat : ℤ)) at he
        rw [show i + ((x - i).toNat : ℤ) = x by omega] at he
        exact he
      | succ r ih =>
        intro x hx hy
        by_cases hxi : x = i
        · subst x
          exact (ei a (r + 1)).trans (ei b (r + 1)).symm
        by_cases hxj : x = j
        · subst x
          exact (ej a (r + 1)).trans (ej b (r + 1)).symm
        rw [← Nat.add_assoc (T a) r 1,
            ← Nat.add_assoc (T b) r 1,
            state (T a + r + 1), state (T b + r + 1)]
        unfold step
        rw [ih (x - 1) (by omega) (by omega),
            ih x hx hy, ih (x + 1) (by omega) (by omega)]
    by_contra hlt
    have hb : -(T a : ℤ) ≤ i := by
      unfold T L
      omega
    apply obstruction (T b) (T a) (by omega) i
      (i + (T a : ℤ)).toNat (by omega)
    intro r _
    exact ⟨(rows r i (by omega) (by omega)).symm,
      (rows r (i + 1) (by omega) (by omega)).symm⟩
  have hinj : Function.Injective
      (fun a : Fin (Fintype.card X + 1) => f a.val) := by
    intro a b e
    have ht := Nat.le_antisymm (le a.val b.val e)
      (le b.val a.val (Eq.symm e))
    have hm : a.val * (p * q) = b.val * (p * q) :=
      Nat.add_left_cancel ht
    apply Fin.ext
    exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hp hq) hm
  have hc := Fintype.card_le_of_injective _ hinj
  rw [Fintype.card_fin] at hc
  omega

/-- Every sufficiently enlarged time interval contains a central bit change. -/
theorem centerColumn_changes (N : ℕ) :
    ∃ t : ℕ, N ≤ t ∧ t ≤ 4 * N + 5 ∧
      centerColumn (t + 1) ≠ centerColumn t := by
  by_contra h
  push_neg at h
  have hc (t : ℕ) (ht : N ≤ t) (hu : t ≤ 4 * N + 6) :
      state t 0 = state N 0 := by
    induction t with
    | zero =>
      have hn : N = 0 := by omega
      subst N
      rfl
    | succ t ih =>
      by_cases hn : N ≤ t
      · exact (h t hn (by omega)).trans (ih hn (by omega))
      · rw [show t.succ = N by omega]
  have clash (s : ℕ) (hs : N ≤ s) (hs' : s ≤ 2 * N + 2)
      (b : Bool)
      (hb : ∀ t : ℕ, s ≤ t → t ≤ 2 * s + 2 →
        state t 1 = b) : False := by
    apply obstruction s (s + 1) (by omega) 0 (s + 1) (by omega)
    intro r hr
    constructor
    · exact (hc (s + r) (by omega) (by omega)).trans
        (hc (s + 1 + r) (by omega) (by omega)).symm
    · exact (hb (s + r) (by omega) (by omega)).trans
        (hb (s + 1 + r) (by omega) (by omega)).symm
  cases h0 : state N 0 with
  | false =>
    by_cases ex : ∃ s : ℕ, N ≤ s ∧ s ≤ 2 * N + 2 ∧
        state s 1 = true
    · obtain ⟨s, hs, hs', he⟩ := ex
      apply clash s hs hs' true
      intro t ht hu
      induction t with
      | zero =>
        have hz : s = 0 := by omega
        subst s
        exact he
      | succ t ih =>
        by_cases hst : s ≤ t
        · change xor (state t 0) (state t 1 || state t 2) = true
          rw [hc t (by omega) (by omega), h0,
              ih hst (by omega)] <;> rfl
        · rw [show t.succ = s by omega]
          exact he
    · apply clash N (by omega) (by omega) false
      intro t ht hu
      cases et : state t 1 with
      | false => rfl
      | true => exact (ex ⟨t, ht, hu, et⟩).elim
  | true =>
    have hl (t : ℕ) (ht : N ≤ t) (hu : t ≤ 2 * N + 1) :
        state t (-1) = false := by
      have he : state (t + 1) 0 = true :=
        (hc (t + 1) (by omega) (by omega)).trans h0
      change xor (state t (-1)) (state t 0 || state t 1) =
        true at he
      rw [hc t ht (by omega), h0] at he
      have gate (a b : Bool) :
          xor a (true || b) = true → a = false := by
        cases a <;> cases b <;> decide
      exact gate _ _ he
    apply obstruction N (N + 1) (by omega) (-1) N (by omega)
    intro r hr
    constructor
    · exact (hl (N + r) (by omega) (by omega)).trans
        (hl (N + 1 + r) (by omega) (by omega)).symm
    · exact (hc (N + r) (by omega) (by omega)).trans
        (hc (N + 1 + r) (by omega) (by omega)).symm

/-- The central column has no eventually constant tail. -/
theorem centerColumn_not_eventually_constant :
    ¬ ∃ N : ℕ, ∀ t : ℕ, N ≤ t →
      centerColumn (t + 1) = centerColumn t := by
  rintro ⟨N, h⟩
  obtain ⟨t, ht, _, he⟩ := centerColumn_changes N
  exact he (h t ht)

/-- Central periodicity would force aperiodicity at every other site. -/
theorem other_columns_of_center_periodic
    (h : ∃ p : ℕ, 0 < p ∧ ∃ N : ℕ,
      ∀ t : ℕ, N ≤ t → centerColumn (t + p) = centerColumn t)
    (j : ℤ) (hj : j ≠ 0) :
    ¬ ∃ q : ℕ, 0 < q ∧ ∃ M : ℕ,
      ∀ t : ℕ, M ≤ t → state (t + q) j = state t j := by
  intro hq
  rcases lt_or_gt_of_ne hj with hlt | hgt
  · exact two_columns_not_eventually_periodic j 0 hlt ⟨hq, h⟩
  · exact two_columns_not_eventually_periodic 0 j hgt ⟨h, hq⟩

lemma periodic_forces_zero_disagreement
    (p N : ℕ) (hp : 0 < p)
    (h : ∀ t : ℕ, N ≤ t →
      centerColumn (t + p) = centerColumn t)
    (u : ℕ) (hu : N ≤ u) :
    ∃ t : ℕ, u ≤ t ∧ t < 2 * u + p ∧
      state t 0 = false ∧ state (t + p) 1 ≠ state t 1 := by
  by_contra hn
  apply obstruction u (u + p) (by omega) (-1)
    (u + p - 1) (by omega)
  intro r hr
  have e₀ : state (u + r) 0 = state (u + p + r) 0 := by
    rw [show u + p + r = u + r + p by omega]
    exact (h (u + r) (by omega)).symm
  have e₁ : state (u + r + 1) 0 =
      state (u + p + r + 1) 0 := by
    rw [show u + p + r + 1 = u + r + 1 + p by omega]
    exact (h (u + r + 1) (by omega)).symm
  have eg : (state (u + r) 0 || state (u + r) 1) =
      (state (u + p + r) 0 || state (u + p + r) 1) := by
    rw [← e₀]
    cases ez : state (u + r) 0 with
    | true => rfl
    | false =>
      have er : state (u + r + p) 1 = state (u + r) 1 := by
        by_contra ne
        exact hn ⟨u + r, by omega, by omega, ez, ne⟩
      rw [show u + p + r = u + r + p by omega, er]
  change xor (state (u + r) (-1))
      (state (u + r) 0 || state (u + r) 1) =
    xor (state (u + p + r) (-1))
      (state (u + p + r) 0 || state (u + p + r) 1) at e₁
  rw [eg] at e₁
  have cancel (a b c : Bool) : xor a c = xor b c → a = b := by
    cases a <;> cases b <;> cases c <;> decide
  exact ⟨cancel _ _ _ e₁, e₀⟩

end Rule30
