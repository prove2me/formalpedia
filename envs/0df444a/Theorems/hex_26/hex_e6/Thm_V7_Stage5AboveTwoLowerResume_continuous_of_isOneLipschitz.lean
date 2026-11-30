-- Prove2me | Theorems.hex_26.hex_e6.Thm_V7_Stage5AboveTwoLowerResume_continuous_of_isOneLipschitz
-- name    : V7.Stage5AboveTwoLowerResume.continuous_of_isOneLipschitz
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:49:53.16907+00:00
-- url     : https://prove2.me/theorems/26e67f11-0bc6-4880-9bfc-2b6c10e4615d
-- title:
--   Stage5 Above Two Lower Resume: continuous of is One Lipschitz
-- statement:
--   A function that is one-Lipschitz for the literal `ell_p` norm is
--   continuous in the ambient product topology.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerResume/InfimalAttainment.lean#L43-L48
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerResume/InfimalAttainment.lean#L43-L48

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

theorem V7.Stage5AboveTwoLowerResume.continuous_of_isOneLipschitz {p : ℝ} (hp : 1 ≤ p)
    {ell : Point d → ℝ} (hlip : IsOneLipschitz p ell) : Continuous ell := by sorry
