-- Prove2me | solution 1 for Auto.aux_reduction_finset_sum_le_scaled
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-30T01:21:56.12008+00:00
-- url     : https://prove2.me/submissions/72135c57-87be-48c0-a8aa-3c1ee323f34c

import Mathlib
set_option autoImplicit false
open MeasureTheory Set Finset Real
open scoped BigOperators ENNReal NNReal
noncomputable section

theorem solution{α : Type*} (Q : Finset α)
    (f g : α → ℝ) (C : ℝ)
    (h : ∀ q ∈ Q, f q ≤ C * g q) :
    (∑ q ∈ Q, f q) ≤ C * ∑ q ∈ Q, g q := by
  calc (∑ q ∈ Q, f q) ≤ ∑ q ∈ Q, C * g q := Finset.sum_le_sum h
    _ = C * ∑ q ∈ Q, g q := by rw [Finset.mul_sum]
