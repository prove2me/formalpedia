-- Prove2me | solution 1 for Auto.sum_orderEmbOfFin
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-30T01:40:31.224932+00:00
-- url     : https://prove2.me/submissions/ca92b041-f024-41a6-ad2f-252fdff96450

import Mathlib
set_option autoImplicit false
open MeasureTheory Set Finset Real
open scoped BigOperators ENNReal NNReal
noncomputable section

theorem solution{J : ℕ} (s : Finset (Fin J)) (f : Fin J → ℝ) :
    (∑ i, f (s.orderEmbOfFin rfl i)) = ∑ j ∈ s, f j := by
  rw [← Finset.sum_coe_sort s]
  exact Fintype.sum_equiv (s.orderIsoOfFin rfl).toEquiv _ _ (fun i => by
    simp [Finset.coe_orderIsoOfFin_apply])
