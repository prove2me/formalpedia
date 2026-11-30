-- Prove2me | solution 1 for NRR.EMP.sum_areaDeviation_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:57:34.804658+00:00
-- url     : https://prove2.me/submissions/5094a490-8557-465f-bb65-9c86d97c5dc1

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_a3.hex_b8.Def_NRR_EMP_EqualAreaWeights
import Definitions.hex_59.hex_ad.Def_NRR_EMP_AreaVectorTarget
import Theorems.hex_11.hex_dc.Thm_NRR_EMP_sum_equalAreaTarget
import Theorems.hex_a0.hex_78.Thm_NRR_sum_EMP_areaVec_eq_area


set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody
open NRR
variable {n : ℕ}
open NRR.EMP
namespace NRR.EMP
theorem _root_.solution
    (K : Geometry.ConvexBody Plane) (s : Fin n → Plane) (w : Fin n → ℝ)
    (hn : 0 < n) (hs : Function.Injective s) :
    ∑ i, EMP.areaDeviation K s w i = 0 := by
  -- Expand the definition of `EMP.areaDeviation`.
  -- Then use `Finset.sum_sub_distrib` to split the sum into two separate sums.
  unfold EMP.areaDeviation
  rw [Finset.sum_sub_distrib];
  convert sub_eq_zero.mpr ( sum_EMP_areaVec_eq_area K s w hs ) using 1;
  · rw [ sum_equalAreaTarget K hn ];
  · exact ⟨ hn.ne' ⟩
end NRR.EMP
