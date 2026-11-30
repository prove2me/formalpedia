-- Prove2me | Theorems.hex_33.hex_6d.Thm_V7_Stage5AboveTwoLowerResume_isCompact_lpNorm_le
-- name    : V7.Stage5AboveTwoLowerResume.isCompact_lpNorm_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:31:14.178802+00:00
-- url     : https://prove2.me/theorems/336de069-a6a9-45a8-ac93-4f0f8cd58ee3
-- title:
--   Stage5 Above Two Lower Resume: is Compact lp Norm le
-- statement:
--   Closed `ell_p` balls are compact in the actual finite-dimensional ambient
--   topology used by the V7 carriers.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerResume/InfimalAttainment.lean#L29-L39
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerResume/InfimalAttainment.lean#L29-L39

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

theorem V7.Stage5AboveTwoLowerResume.isCompact_lpNorm_le {p chi : ℝ} (hp : 1 ≤ p) {d : ℕ} :
    IsCompact {v : Point d | lpNorm p v ≤ chi} := by sorry
