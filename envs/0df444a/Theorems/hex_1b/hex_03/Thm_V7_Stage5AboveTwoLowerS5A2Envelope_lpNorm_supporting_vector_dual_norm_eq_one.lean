-- Prove2me | Theorems.hex_1b.hex_03.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_lpNorm_supporting_vector_dual_norm_eq_one
-- name    : V7.Stage5AboveTwoLowerS5A2Envelope.lpNorm_supporting_vector_dual_norm_eq_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:10:40.943722+00:00
-- url     : https://prove2.me/theorems/1b034fb0-3465-5d57-adb6-e331d40292a3
-- title:
--   Stage5 Above Two Lower S5 A2 Envelope: lp Norm supporting vector dual norm eq one
-- statement:
--   Every supporting vector of the nonzero `ell_p` norm has exact dual norm
--   one.  The upper estimate uses the repository's kernel-closed norming vector.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/OutsideGradient.lean#L12-L44
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/OutsideGradient.lean#L12-L44

import Definitions.hex_e0.hex_23.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_QueryGap
import Definitions.hex_fa.hex_38.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_OutsideGradient
set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5ARepair
open Stage5AboveTwoLower.S5AFinalRepair
open Stage5AboveTwoLowerResume

theorem V7.Stage5AboveTwoLowerS5A2Envelope.lpNorm_supporting_vector_dual_norm_eq_one {p : ℝ} (hp : 1 < p)
    {y g : Point d} (hy : y ≠ 0)
    (hsupport : ∀ z : Point d,
      lpNorm p y + O3.pairing g (z - y) ≤ lpNorm p z) :
    lpNorm (conjugateExponent p) g = 1 := by sorry
