-- Prove2me | Theorems.hex_2c.hex_67.Thm_V7_Stage5AboveTwoLowerResume_lpNorm_le_lpNorm_of_exponent_le
-- name    : V7.Stage5AboveTwoLowerResume.lpNorm_le_lpNorm_of_exponent_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:30:29.935969+00:00
-- url     : https://prove2.me/theorems/2c675622-db6f-4170-a8fa-1d963877f5ad
-- title:
--   Stage5 Above Two Lower Resume: lp Norm le lp Norm of exponent le
-- statement:
--   Monotonicity of the unnormalised finite-dimensional `ell_p` norms in the
--   exponent, proved in the literal `lpNorm` representation used by V7.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerResume/InfimalAttainment.lean#L64-L110
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerResume/InfimalAttainment.lean#L64-L110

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

theorem V7.Stage5AboveTwoLowerResume.lpNorm_le_lpNorm_of_exponent_le {r p : ℝ}
    (hr : 1 ≤ r) (hrp : r ≤ p) {d : ℕ} (x : Point d) :
    lpNorm p x ≤ lpNorm r x := by sorry
