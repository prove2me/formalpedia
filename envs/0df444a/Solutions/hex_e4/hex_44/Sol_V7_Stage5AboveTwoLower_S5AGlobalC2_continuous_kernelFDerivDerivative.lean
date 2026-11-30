-- Prove2me | solution 1 for V7.Stage5AboveTwoLower.S5AGlobalC2.continuous_kernelFDerivDerivative
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:54:58.395809+00:00
-- url     : https://prove2.me/submissions/a4bedb48-e5a9-46f2-a070-39c6f90a6fba

import Definitions.hex_25.hex_a6.Def_V7_Proofs_Stage5AboveTwoLowerS5AGlobalC2_Continuity
import Definitions.hex_44.hex_49.Def_V7_Proofs_Stage5AboveTwoLowerS5AGlobalC2_Calculus
import Theorems.hex_a3.hex_c0.Thm_V7_Stage5AboveTwoLower_S5AGlobalC2_continuous_kernelHessian


set_option autoImplicit true
open V7 V7.Stage5AboveTwoLower V7.Stage5AboveTwoLower.S5AGlobalC2
open S5ARepair
namespace V7.Stage5AboveTwoLower.S5AGlobalC2
theorem _root_.solution {r theta : ℝ}
    (hr : 2 < r) (htheta : 1 < theta) (htr : 2 * theta < r) {d : ℕ} :
    Continuous (kernelFDerivDerivative (d := d) r theta) := by
  exact ((ContinuousLinearMap.compL ℝ (Point d) (Point d) (Point d →L[ℝ] ℝ))
    (pairingCLMCLM (d := d))).continuous.comp
      (continuous_kernelHessian hr htheta htr)
end V7.Stage5AboveTwoLower.S5AGlobalC2
