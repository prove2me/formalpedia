-- Prove2me | Theorems.hex_1d.hex_28.Thm_V7_Stage5AboveTwoLower_S5ARepair_localSmoothingValue_eq_of_minimizer
-- name    : V7.Stage5AboveTwoLower.S5ARepair.localSmoothingValue_eq_of_minimizer
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:00:26.591669+00:00
-- url     : https://prove2.me/theorems/1d28ecf6-d13f-4482-89ea-60ac3c823f54
-- title:
--   S5 ARepair: local Smoothing Value eq of minimizer
-- statement:
--   The S5 ARepair construction uses the local Smoothing Value eq of minimizer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5ARepair/InfimalLocality.lean#L53-L67
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5ARepair/InfimalLocality.lean#L53-L67

import Definitions.hex_11.hex_12.Def_V7_Proofs_Stage5AboveTwoLower_LocalityBridge
import Definitions.hex_8f.hex_cd.Def_O3_Stage2RouteC
import Definitions.hex_aa.hex_87.Def_V7_Proofs_Stage5AboveTwoLowerS5ARepair_InfimalLocality
set_option autoImplicit true
open V7 V7.Stage5AboveTwoLower V7.Stage5AboveTwoLower.S5ARepair

theorem V7.Stage5AboveTwoLower.S5ARepair.localSmoothingValue_eq_of_minimizer
    (kernel : SmoothingKernelData p d) (chi : ℝ) (ell : Point d → ℝ)
    (x v : Point d) (hv : IsInfimalMinimizer kernel chi ell x v) :
    localSmoothingValue kernel chi ell x = smoothingCost kernel chi ell x v := by sorry
