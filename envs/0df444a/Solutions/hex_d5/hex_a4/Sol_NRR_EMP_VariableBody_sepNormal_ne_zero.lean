-- Prove2me | solution 1 for NRR.EMP.VariableBody.sepNormal_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T10:33:50.412767+00:00
-- url     : https://prove2.me/submissions/fb070508-aeea-4b27-9a9f-1a8af9a19296

import Definitions.hex_23.hex_4e.Def_NRR_EMP_VariableBody_Basic
import Definitions.hex_72.hex_d0.Def_NRR_PowerDiagram_CellAreaContinuityWeights
import Definitions.hex_18.hex_53.Def_NRR_ConfigurationSpace
import Definitions.hex_53.hex_22.Def_NRR_EMP_VariableBody_HalfspaceCoefficients
import Theorems.hex_49.hex_40.Thm_NRR_PowerDiagram_sepNormal_ne_zero_of_injective


set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody
open scoped RealInnerProductSpace
open NRR NRR.EMP NRR.EMP.VariableBody
variable {K : Geometry.ConvexBody Plane} {A : ℝ} {n : ℕ} (hA : 0 < A)
namespace NRR.EMP.VariableBody
theorem _root_.solution
    (s : Config n) {i j : Fin n} (hij : i ≠ j) :
    sepNormal s i j ≠ 0 :=
  PowerDiagram.sepNormal_ne_zero_of_injective s.pts s.injective_pts hij
end NRR.EMP.VariableBody
