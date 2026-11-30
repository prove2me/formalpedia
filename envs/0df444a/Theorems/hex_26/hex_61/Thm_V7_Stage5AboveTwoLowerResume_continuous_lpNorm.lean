-- Prove2me | Theorems.hex_26.hex_61.Thm_V7_Stage5AboveTwoLowerResume_continuous_lpNorm
-- name    : V7.Stage5AboveTwoLowerResume.continuous_lpNorm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:49:36.967876+00:00
-- url     : https://prove2.me/theorems/266198c2-4fbc-5f9a-b74a-3b75289651f7
-- title:
--   Stage5 Above Two Lower Resume: continuous lp Norm
-- statement:
--   Continuity of the literal finite-dimensional `ell_p` norm in the ambient
--   product topology.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerResume/InfimalAttainment.lean#L15-L25
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerResume/InfimalAttainment.lean#L15-L25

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

theorem V7.Stage5AboveTwoLowerResume.continuous_lpNorm {p : ℝ} (hp : 1 ≤ p) {d : ℕ} :
    Continuous (fun z : Point d ↦ lpNorm p z) := by sorry
