-- Prove2me | solution 1 for PvsNP.DyadicObservableFactor.linear_observable_interval_composes
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-06T11:03:49.943829+00:00
-- url     : https://prove2.me/submissions/eed156af-a442-4b44-a5b1-50fb4a6c40e4

import Mathlib

set_option autoImplicit false

namespace PvsNP.DyadicObservableFactor

/-- A parent relation defined by vanishing generators follows from two
child relations when the generator identity holds symbolically. -/
theorem interval_zero_glue {S K R : Type} [Fintype K] [Semiring R]
    (left right parent : K → S → S → R)
    (leftWeight rightWeight : K → K → S → S → S → R)
    (identity : ∀ k x y z,
      parent k x z =
        (∑ j, leftWeight k j x y z * left j x y) +
        ∑ j, rightWeight k j x y z * right j y z)
    (x y z : S) (first : ∀ j, left j x y = 0) (second : ∀ j, right j y z = 0) :
    ∀ k, parent k x z = 0 := by
  intro k
  rw [identity k x y z]
  simp [first, second]

def residual {S V : Type} [AddCommGroup V] (operator : AddMonoid.End V)
    (observe : S → V) (duration : ℕ) (first last : S) : V :=
  observe last - (operator^duration) (observe first)

/-- A linear observable gives an exact composition identity on arbitrary
symbolic endpoints, irrespective of the full state's dynamics. -/
theorem residual_compose {S V : Type} [AddCommGroup V] (operator : AddMonoid.End V)
    (observe : S → V) (a b : ℕ) (first middle last : S) :
    residual operator observe (a+b) first last =
      residual operator observe b middle last +
        (operator^b) (residual operator observe a first middle) := by
  have composite : (operator^b) ((operator^a) (observe first)) =
      (operator^(a+b)) (observe first) := by
    change ((operator^b)*(operator^a)) (observe first) = _
    rw [← pow_add, Nat.add_comm b a]
  unfold residual
  rw [map_sub, composite]
  abel

/-- A local factor identity authenticates the base pair of every interval. -/
theorem residual_genuine {S V : Type} [AddCommGroup V] (operator : AddMonoid.End V)
    (step : S → S) (observe : S → V) (factor : ∀ x, observe (step x) = operator (observe x))
    (duration : ℕ) (seed : S) :
    residual operator observe duration seed (step^[duration] seed) = 0 := by
  have run : observe (step^[duration] seed) = (operator^duration) (observe seed) := by
    induction duration with
    | zero => rfl
    | succ t ih =>
      rw [Function.iterate_succ_apply', factor, ih, pow_succ']
      rfl
  simp only [residual, run, sub_self]

abbrev Tracks := (ℤ → ZMod 2) × (ℤ → ZMod 2)

def parity (row : Tracks) (x : ℤ) : ZMod 2 := row.1 x + row.2 x

def shift : AddMonoid.End (ℤ → ZMod 2) where
  toFun := fun row x => row (x-1)
  map_zero' := rfl
  map_add' := fun _ _ => rfl

def hiddenStep (worker : Tracks → ℤ → ZMod 2) (row : Tracks) : Tracks :=
  (worker row, fun x => worker row x + parity row (x-1))

/-- An arbitrary nonlinear worker contributes to both tracks. Their parity
still follows the one-site shift. -/
theorem hidden_parity_factor (worker : Tracks → ℤ → ZMod 2) (row : Tracks) :
    parity (hiddenStep worker row) = shift (parity row) := by
  funext x
  have twice (a : ZMod 2) : a+a = 0 := by fin_cases a <;> decide
  change worker row x + (worker row x + parity row (x-1)) = parity row (x-1)
  rw [← add_assoc, twice, zero_add]

#print axioms residual_compose
#print axioms residual_genuine
#print axioms hidden_parity_factor

end PvsNP.DyadicObservableFactor

open PvsNP.DyadicObservableFactor

theorem solution {S V : Type} [AddCommGroup V] (operator : AddMonoid.End V)
    (observe : S → V) (a b : ℕ) (first middle last : S) :
    observe last - (operator^(a+b)) (observe first) =
      (observe last - (operator^b) (observe middle)) +
        (operator^b) (observe middle - (operator^a) (observe first)) := by
  exact residual_compose operator observe a b first middle last
