-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.nonpositiveConvolutionRootSupport
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T10:20:58.363514+00:00
-- url     : https://prove2.me/submissions/81e3c420-4322-4a0a-a6d6-1ea9254c220d

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Algebra.Order.BigOperators.Group.Finset
open MeasureTheory Set
open scoped NNReal ENNReal BigOperators
set_option autoImplicit false

/-- An iid convolution root of a law supported on the nonpositive spatial
half-line must itself be supported on that half-line. -/
theorem solution (n : Nat) (hn : 0 < n)
    (nu : Measure (NNReal × Real)) [IsProbabilityMeasure nu]
    (h : ∀ᵐ x : Fin n → NNReal × Real ∂Measure.pi (fun _ => nu),
      (∑ i, (x i).2) ≤ 0) :
    ∀ᵐ z ∂nu, z.2 ≤ 0 := by
  let A : Set (NNReal × Real) := {z | 0 < z.2}
  have hA : MeasurableSet A := measurableSet_lt measurable_const measurable_snd
  have hnul : Measure.pi (fun _ : Fin n => nu) (Set.pi Set.univ (fun _ => A)) = 0 := by
    apply measure_mono_null _ (ae_iff.mp h)
    intro x hx
    have hneg : ∀ i : Fin n, 0 < (x i).2 := fun i => hx i (Set.mem_univ i)
    have hsum : 0 < ∑ i : Fin n, (x i).2 := by
      have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      exact Finset.sum_pos (fun i _ => hneg i) hne
    exact not_le.mpr hsum
  rw [Measure.pi_pi] at hnul
  have hz : nu A = 0 := by
    by_contra hne
    exact (Finset.prod_ne_zero_iff.mpr fun _ _ => hne) hnul
  exact ae_iff.mpr (by simpa [A, not_le] using hz)
