-- Prove2me | solution 1 for NRR.EMP.VariableBody.solidBody_carrier
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T10:29:34.301021+00:00
-- url     : https://prove2.me/submissions/889160c0-bb66-4eb3-be1d-4b3bfaf24928

import Definitions.hex_22.hex_e9.Def_NRR_EMP_VariableBody_Phase1Interface
import Definitions.hex_24.hex_f5.Def_NRR_PowerDiagram_BodyCells
import Definitions.hex_a3.hex_b8.Def_NRR_EMP_EqualAreaWeights
import Definitions.hex_b5.hex_1c.Def_NRR_EMP_WeightSpace
import Definitions.hex_5b.hex_c0.Def_NRR_EMP_NormalizedWeightSelection
import Definitions.hex_23.hex_4e.Def_NRR_EMP_VariableBody_Basic

set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody
open NRR NRR.EMP NRR.EMP.VariableBody
namespace NRR.EMP.VariableBody
theorem _root_.solution
    {K : Geometry.ConvexBody Plane} {A : ℝ}
    (hA : 0 < A) (C : BodySpace K A) :
    (solidBody hA C : Set Plane) = (C.body : Set Plane) :=
  rfl
end NRR.EMP.VariableBody
