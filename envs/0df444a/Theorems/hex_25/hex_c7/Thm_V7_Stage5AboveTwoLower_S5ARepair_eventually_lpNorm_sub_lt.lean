-- Prove2me | Theorems.hex_25.hex_c7.Thm_V7_Stage5AboveTwoLower_S5ARepair_eventually_lpNorm_sub_lt
-- name    : V7.Stage5AboveTwoLower.S5ARepair.eventually_lpNorm_sub_lt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:04:57.130061+00:00
-- url     : https://prove2.me/theorems/25c7d2ee-a17c-5d24-be8d-2f582d768a11
-- title:
--   S5 ARepair: eventually lp Norm sub lt
-- statement:
--   The S5 ARepair construction uses the eventually lp Norm sub lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5ARepair/InfimalLocality.lean#L30-L43
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5ARepair/InfimalLocality.lean#L30-L43

import Definitions.hex_11.hex_12.Def_V7_Proofs_Stage5AboveTwoLower_LocalityBridge
import Definitions.hex_8f.hex_cd.Def_O3_Stage2RouteC
import Definitions.hex_aa.hex_87.Def_V7_Proofs_Stage5AboveTwoLowerS5ARepair_InfimalLocality
set_option autoImplicit true
open V7 V7.Stage5AboveTwoLower V7.Stage5AboveTwoLower.S5ARepair

theorem V7.Stage5AboveTwoLower.S5ARepair.eventually_lpNorm_sub_lt {p eta : ℝ} (hp : 1 ≤ p)
    (heta : 0 < eta) (x : Point d) :
    ∀ᶠ y in nhds x, lpNorm p (y - x) < eta := by sorry
