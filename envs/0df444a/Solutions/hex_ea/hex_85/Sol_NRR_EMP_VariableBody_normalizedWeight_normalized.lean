-- Prove2me | solution 1 for NRR.EMP.VariableBody.normalizedWeight_normalized
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T10:31:00.013135+00:00
-- url     : https://prove2.me/submissions/403fc3bb-1e48-45b2-8364-fd8e650c145a

import Definitions.hex_22.hex_e9.Def_NRR_EMP_VariableBody_Phase1Interface
import Definitions.hex_24.hex_f5.Def_NRR_PowerDiagram_BodyCells
import Definitions.hex_a3.hex_b8.Def_NRR_EMP_EqualAreaWeights
import Definitions.hex_b5.hex_1c.Def_NRR_EMP_WeightSpace
import Definitions.hex_5b.hex_c0.Def_NRR_EMP_NormalizedWeightSelection
import Definitions.hex_23.hex_4e.Def_NRR_EMP_VariableBody_Basic
import Theorems.hex_4f.hex_53.Thm_NRR_EMP_normalizedWeight_normalized


set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody
open NRR NRR.EMP NRR.EMP.VariableBody
namespace NRR.EMP.VariableBody
theorem _root_.solution
    {K : Geometry.ConvexBody Plane} {A : ℝ} {n : ℕ}
    (hA : 0 < A) (hn : 0 < n)
    (C : BodySpace K A) (s : Config n) :
    EMP.WeightNormalized (normalizedWeight hA hn C s) :=
  EMP.normalizedWeight_normalized (solidBody hA C) s.pts hn s.injective_pts
end NRR.EMP.VariableBody
