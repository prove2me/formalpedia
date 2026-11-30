-- Prove2me | solution 1 for NRR.EMP.VariableBody.abs_weight_sub_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T10:37:02.615144+00:00
-- url     : https://prove2.me/submissions/8c916399-9d14-46dd-8902-3d40023f8e81

import Mathlib
import Definitions.hex_23.hex_4e.Def_NRR_EMP_VariableBody_Basic
import Definitions.hex_92.hex_ef.Def_NRR_EMP_VariableBody_CompactSiteFamily
import Definitions.hex_a3.hex_59.Def_NRR_EMP_PowerCellPositiveArea
import Definitions.hex_15.hex_8a.Def_NRR_EMP_VariableBody_WeightBounds
import Theorems.hex_57.hex_89.Thm_NRR_EMP_VariableBody_pairwise_weight_sub_le

set_option autoImplicit true
open NRR NRR.Geometry NRR.PowerDiagram
open NRR NRR.EMP NRR.EMP.VariableBody
variable {X : Type*} [MetricSpace X] [CompactSpace X] {n : ℕ}
variable {K : Geometry.ConvexBody Plane} {A : ℝ}
namespace NRR.EMP.VariableBody
theorem _root_.solution
    (sites : SiteFamily X n)
    (hA : 0 < A) (hn : 0 < n)
    {C : BodySpace K A} {x : X} {w : Fin n → ℝ}
    (hw : IsEqualAreaWeight hA C (sites x) w)
    (i j : Fin n) :
    |w i - w j| ≤ weightBound K sites := by
  apply abs_le.mpr
  refine ⟨?_, ?_⟩
  · linarith [pairwise_weight_sub_le sites hA hn hw i j]
  · exact pairwise_weight_sub_le sites hA hn hw j i
end NRR.EMP.VariableBody
