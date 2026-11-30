-- Prove2me | Theorems.hex_42.hex_2c.Thm_V7_Stage5AboveTwoLower_S5ARepair_hasFDerivAt_lowerKernelPhi_of_ne_zero
-- name    : V7.Stage5AboveTwoLower.S5ARepair.hasFDerivAt_lowerKernelPhi_of_ne_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:05:30.697963+00:00
-- url     : https://prove2.me/theorems/422cfd13-6888-483a-b6d5-95c89c78ba6a
-- title:
--   S5 ARepair: has FDeriv At lower Kernel Phi of ne zero
-- statement:
--   The S5 ARepair construction uses the has FDeriv At lower Kernel Phi of ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5ARepair/KernelAmbientNonzero.lean#L54-L73
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5ARepair/KernelAmbientNonzero.lean#L54-L73

import Definitions.hex_9d.hex_ca.Def_V7_Proofs_Stage5AboveTwoLowerS5ARepair_KernelLineCalculus
import Definitions.hex_f9.hex_d9.Def_V7_Proofs_Stage5AboveTwoLowerS5ARepair_KernelAmbientNonzero
set_option autoImplicit true
open scoped BigOperators
open V7 V7.Stage5AboveTwoLower V7.Stage5AboveTwoLower.S5ARepair

theorem V7.Stage5AboveTwoLower.S5ARepair.hasFDerivAt_lowerKernelPhi_of_ne_zero {r theta : ℝ}
    (hr : 1 < r) (x : Point d) (hx : x ≠ 0) :
    HasFDerivAt (lowerKernelPhi r theta) (kernelFDeriv r theta x) x := by sorry
