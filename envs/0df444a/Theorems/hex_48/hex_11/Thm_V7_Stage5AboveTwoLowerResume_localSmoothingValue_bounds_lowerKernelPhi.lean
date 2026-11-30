-- Prove2me | Theorems.hex_48.hex_11.Thm_V7_Stage5AboveTwoLowerResume_localSmoothingValue_bounds_lowerKernelPhi
-- name    : V7.Stage5AboveTwoLowerResume.localSmoothingValue_bounds_lowerKernelPhi
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:50:31.474225+00:00
-- url     : https://prove2.me/theorems/4811d7e3-48de-4429-91d5-049ab4824cf4
-- title:
--   Stage5 Above Two Lower Resume: local Smoothing Value bounds lower Kernel Phi
-- statement:
--   Exact approximation bounds for the concrete infimal value.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerResume/InfimalAttainment.lean#L321-L348
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerResume/InfimalAttainment.lean#L321-L348

import Definitions.hex_aa.hex_87.Def_V7_Proofs_Stage5AboveTwoLowerS5ARepair_InfimalLocality
import Definitions.hex_c4.hex_d5.Def_V7_Proofs_Stage5AboveTwoLowerS5AFinalRepair_OriginFrechet
import Definitions.hex_44.hex_49.Def_V7_Proofs_Stage5AboveTwoLowerS5AGlobalC2_Calculus
import Definitions.hex_dd.hex_6d.Def_V7_Proofs_Stage5AboveTwoLowerResume_InfimalAttainment
set_option autoImplicit true
open scoped BigOperators
open V7 V7.Stage5AboveTwoLowerResume
open Stage5AboveTwoLower.S5ARepair
open Stage5AboveTwoLower.S5AFinalRepair
open Stage5AboveTwoLower

theorem V7.Stage5AboveTwoLowerResume.localSmoothingValue_bounds_lowerKernelPhi
    (kernel : SmoothingKernelData p d) {r theta chi : ℝ}
    (hr : 2 < r) (hrp : r ≤ p) (htheta : 1 < theta)
    (htr : 2 * theta < r) (hchi : 0 < chi)
    (hkernelPhi : kernel.phi = lowerKernelPhi r theta)
    (ell : Point d → ℝ) (hlip : IsOneLipschitz p ell) (x : Point d) :
    ell x - chi ≤ localSmoothingValue kernel chi ell x ∧
      localSmoothingValue kernel chi ell x ≤ ell x := by sorry
