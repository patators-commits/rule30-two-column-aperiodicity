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
