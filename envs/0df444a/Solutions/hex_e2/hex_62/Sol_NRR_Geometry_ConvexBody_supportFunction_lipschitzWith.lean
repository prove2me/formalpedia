-- Prove2me | solution 1 for NRR.Geometry.ConvexBody.supportFunction_lipschitzWith
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T13:17:17.441056+00:00
-- url     : https://prove2.me/submissions/2ee81abd-7fb3-40ef-ae05-3b648e48df83

import Definitions.hex_07.hex_e9.Def_NRR_Geometry_ConvexBody_SupportFunctionBasic
import Definitions.hex_4b.hex_91.Def_NRR_Geometry_ConvexBody_SupportFunctionContinuity
import Theorems.hex_78.hex_ee.Thm_NRR_Geometry_ConvexBody_supportFunction_lipschitz_with_radius

set_option autoImplicit true
set_option linter.unusedVariables false
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
namespace NRR.Geometry.ConvexBody
theorem _root_.solution
    (K : ConvexBody E) {R : ℝ} (hRnn : 0 ≤ R)
    (hR : ∀ x ∈ (K : Set E), ‖x‖ ≤ R) :
    LipschitzWith R.toNNReal (fun u : E => supportFunction K u) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro u v
  rw [Real.dist_eq, Real.coe_toNNReal R hRnn, dist_eq_norm]
  exact K.supportFunction_lipschitz_with_radius hR u v
end NRR.Geometry.ConvexBody
