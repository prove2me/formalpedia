-- Prove2me | Theorems.hex_2e.hex_f2.Thm_V7_Stage5AboveTwoLowerResume_lowerKernelPhi_dominates_outer_quarter
-- name    : V7.Stage5AboveTwoLowerResume.lowerKernelPhi_dominates_outer_quarter
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:50:24.770111+00:00
-- url     : https://prove2.me/theorems/2ef2fa15-be7b-4bc5-8237-c6cd5149db64
-- title:
--   Stage5 Above Two Lower Resume: lower Kernel Phi dominates outer quarter
-- statement:
--   The concrete kernel cost already beats the Lipschitz loss on the fixed
--   outer quarter of the smoothing ball when `theta < 5/4`.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerResume/InfimalAttainment.lean#L159-L170
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerResume/InfimalAttainment.lean#L159-L170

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

theorem V7.Stage5AboveTwoLowerResume.lowerKernelPhi_dominates_outer_quarter {p r theta : ℝ}
    (hr : 1 ≤ r) (hrp : r ≤ p) (htheta : 1 < theta)
    (hthetaUpper : theta < 5 / 4) {d : ℕ} (u : Point d)
    (huLower : 3 / 4 < lpNorm p u) (huUpper : lpNorm p u ≤ 1) :
    lpNorm p u < lowerKernelPhi r theta u := by sorry
