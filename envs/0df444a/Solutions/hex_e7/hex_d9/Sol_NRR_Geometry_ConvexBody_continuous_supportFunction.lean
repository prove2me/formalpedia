-- Prove2me | solution 1 for NRR.Geometry.ConvexBody.continuous_supportFunction
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T13:23:21.069506+00:00
-- url     : https://prove2.me/submissions/81b14fb5-be9d-4378-aa0c-56223b54bcdc

import Definitions.hex_07.hex_e9.Def_NRR_Geometry_ConvexBody_SupportFunctionBasic
import Definitions.hex_4b.hex_91.Def_NRR_Geometry_ConvexBody_SupportFunctionContinuity
import Theorems.hex_d3.hex_8d.Thm_NRR_Geometry_ConvexBody_exists_radius_bound
import Theorems.hex_e2.hex_62.Thm_NRR_Geometry_ConvexBody_supportFunction_lipschitzWith

set_option autoImplicit true
set_option linter.unusedVariables false
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
namespace NRR.Geometry.ConvexBody
theorem _root_.solution
    (K : ConvexBody E) :
    Continuous (fun u : E => supportFunction K u) := by
  obtain ⟨R, hRnn, hR⟩ := K.exists_radius_bound
  exact (K.supportFunction_lipschitzWith hRnn hR).continuous
end NRR.Geometry.ConvexBody
