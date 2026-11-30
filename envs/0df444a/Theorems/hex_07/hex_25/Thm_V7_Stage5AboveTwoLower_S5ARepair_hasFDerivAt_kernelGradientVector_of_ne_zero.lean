-- Prove2me | Theorems.hex_07.hex_25.Thm_V7_Stage5AboveTwoLower_S5ARepair_hasFDerivAt_kernelGradientVector_of_ne_zero
-- name    : V7.Stage5AboveTwoLower.S5ARepair.hasFDerivAt_kernelGradientVector_of_ne_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:07:37.558752+00:00
-- url     : https://prove2.me/theorems/07257eb5-da55-47c3-8ec6-844229218ee4
-- title:
--   S5 ARepair: has FDeriv At kernel Gradient Vector of ne zero
-- statement:
--   The S5 ARepair construction uses the has FDeriv At kernel Gradient Vector of ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5ARepair/KernelAmbientHessian.lean#L23-L72
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5ARepair/KernelAmbientHessian.lean#L23-L72

import Definitions.hex_f9.hex_d9.Def_V7_Proofs_Stage5AboveTwoLowerS5ARepair_KernelAmbientNonzero
import Definitions.hex_09.hex_e3.Def_V7_Proofs_Stage5AboveTwoLowerS5ARepair_KernelAmbientHessian
set_option autoImplicit true
open V7 V7.Stage5AboveTwoLower V7.Stage5AboveTwoLower.S5ARepair

theorem V7.Stage5AboveTwoLower.S5ARepair.hasFDerivAt_kernelGradientVector_of_ne_zero {r theta : ℝ}
    (hr : 2 < r) (x : Point d) (hx : x ≠ 0) :
    HasFDerivAt (kernelGradientVector r theta)
      (kernelHessian r theta x) x := by sorry
