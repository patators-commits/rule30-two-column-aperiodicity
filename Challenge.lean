module

public import Mathlib.Data.Int.Basic
public import Mathlib.Tactic

@[expose] public section

namespace Rule30

def step (row : ℤ → Bool) : ℤ → Bool :=
  fun i => xor (row (i - 1)) (row i || row (i + 1))

def state : ℕ → ℤ → Bool
  | 0     => fun i => decide (i = 0)
  | t + 1 => step (state t)

def centerColumn (t : ℕ) : Bool := state t 0

end Rule30

namespace Rule30

theorem two_columns_not_eventually_periodic (i j : ℤ) (hij : i < j) :
    ¬ ((∃ p : ℕ, 0 < p ∧ ∃ N : ℕ,
          ∀ t : ℕ, N ≤ t → state (t + p) i = state t i) ∧
       (∃ q : ℕ, 0 < q ∧ ∃ M : ℕ,
          ∀ t : ℕ, M ≤ t → state (t + q) j = state t j)) := by
  sorry

theorem centerColumn_changes (N : ℕ) :
    ∃ t : ℕ, N ≤ t ∧ t ≤ 4 * N + 5 ∧
      centerColumn (t + 1) ≠ centerColumn t := by
  sorry

theorem other_columns_of_center_periodic
    (h : ∃ p : ℕ, 0 < p ∧ ∃ N : ℕ,
      ∀ t : ℕ, N ≤ t → centerColumn (t + p) = centerColumn t)
    (j : ℤ) (hj : j ≠ 0) :
    ¬ ∃ q : ℕ, 0 < q ∧ ∃ M : ℕ,
      ∀ t : ℕ, M ≤ t → state (t + q) j = state t j := by
  sorry

end Rule30
