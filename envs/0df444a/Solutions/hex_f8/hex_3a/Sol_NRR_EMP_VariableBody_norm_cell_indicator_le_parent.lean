-- Prove2me | solution 1 for NRR.EMP.VariableBody.norm_cell_indicator_le_parent
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T10:35:41.12597+00:00
-- url     : https://prove2.me/submissions/32f13d66-19c6-4b65-8f55-3b15cd7be082

import Mathlib
import Definitions.hex_23.hex_4e.Def_NRR_EMP_VariableBody_Basic
import Definitions.hex_30.hex_7e.Def_NRR_EMP_VariableBody_IndicatorStability
import Definitions.hex_c8.hex_94.Def_NRR_EMP_VariableBody_CellAreaContinuity
import Theorems.hex_3b.hex_6e.Thm_NRR_EMP_VariableBody_cellSet_subset_parent


set_option autoImplicit true
open MeasureTheory Filter Topology
open NRR NRR.Geometry NRR.Geometry.ConvexBody
open scoped RealInnerProductSpace
open NRR NRR.EMP NRR.EMP.VariableBody
variable {K : Geometry.ConvexBody Plane} {A : ℝ} {n : ℕ}
namespace NRR.EMP.VariableBody
theorem _root_.solution
    (hA : 0 < A) (C : BodySpace K A)
    (s : Config n) (w : Fin n → ℝ) (i : Fin n) (x : Plane) :
    ‖(cellSet hA C s w i).indicator (fun _ => (1 : ℝ)) x‖
      ≤ (K : Set Plane).indicator (fun _ => (1 : ℝ)) x := by
  by_cases hx : x ∈ cellSet hA C s w i
  · have hxK : x ∈ (K : Set Plane) := cellSet_subset_parent hA C s w i hx
    rw [Set.indicator_of_mem hx, Set.indicator_of_mem hxK]
    norm_num
  · rw [Set.indicator_of_notMem hx, norm_zero]
    exact Set.indicator_nonneg (fun _ _ => zero_le_one) x
end NRR.EMP.VariableBody
