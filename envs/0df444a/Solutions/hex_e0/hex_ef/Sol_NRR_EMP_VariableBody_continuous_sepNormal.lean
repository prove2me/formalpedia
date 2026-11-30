-- Prove2me | solution 1 for NRR.EMP.VariableBody.continuous_sepNormal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T10:33:49.596939+00:00
-- url     : https://prove2.me/submissions/1043c338-2a5f-4e79-ac31-20c32f7ccfc3

import Definitions.hex_23.hex_4e.Def_NRR_EMP_VariableBody_Basic
import Definitions.hex_72.hex_d0.Def_NRR_PowerDiagram_CellAreaContinuityWeights
import Definitions.hex_18.hex_53.Def_NRR_ConfigurationSpace
import Definitions.hex_53.hex_22.Def_NRR_EMP_VariableBody_HalfspaceCoefficients
import Theorems.hex_ee.hex_5a.Thm_NRR_Config_continuous_pts


set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody
open scoped RealInnerProductSpace
open NRR NRR.EMP NRR.EMP.VariableBody
variable {K : Geometry.ConvexBody Plane} {A : ℝ} {n : ℕ} (hA : 0 < A)
namespace NRR.EMP.VariableBody
theorem _root_.solution (i j : Fin n) :
    Continuous fun s : Config n => sepNormal s i j := by
  unfold sepNormal PowerDiagram.sepNormal
  have hj : Continuous fun s : Config n => s.pts j :=
    (continuous_apply j).comp Config.continuous_pts
  have hi : Continuous fun s : Config n => s.pts i :=
    (continuous_apply i).comp Config.continuous_pts
  exact (hj.sub hi).const_smul (2 : ℝ)
end NRR.EMP.VariableBody
