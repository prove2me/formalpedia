-- Prove2me | Theorems.hex_22.hex_d4.Thm_O3_Stage3Anchor_sign_mul_abs_rpow_sub_one
-- name    : O3.Stage3Anchor.sign_mul_abs_rpow_sub_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:25:46.258483+00:00
-- url     : https://prove2.me/theorems/22d4cbaf-c8fc-5fe2-8cec-6a53beae3e16
-- title:
--   Stage3 Anchor: sign mul abs rpow sub one
-- statement:
--   Coordinate identity behind the source sign-power formula.  It covers a
--   zero coordinate even when `q - 2` is negative.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage3AnchorNorming.lean#L30-L57
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage3AnchorNorming.lean#L30-L57

import Definitions.hex_15.hex_ca.Def_O3_Anchor
import Definitions.hex_5e.hex_3f.Def_O3_Stage2RouteB
import Definitions.hex_8f.hex_cd.Def_O3_Stage2RouteC
import Definitions.hex_49.hex_c2.Def_O3_Stage2RouteD
import Definitions.hex_04.hex_3f.Def_O3_Stage3AnchorNorming
set_option autoImplicit true
open O3
open O3.Stage3Anchor

theorem O3.Stage3Anchor.sign_mul_abs_rpow_sub_one {q a : ℝ} (hq : 1 < q) :
    (SignType.sign a : ℝ) * |a| ^ (q - 1) = |a| ^ (q - 2) * a := by sorry
