-- Prove2me | Theorems.hex_16.hex_27.Thm_V7_Stage6StrictDeterministic_affineTrace_get
-- name    : V7.Stage6StrictDeterministic.affineTrace_get
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:30:37.696701+00:00
-- url     : https://prove2.me/theorems/1627e407-37c5-52aa-8cd4-1b53c5e6b6f0
-- title:
--   Stage6 Strict Deterministic: affine Trace get
-- statement:
--   The Stage6 Strict Deterministic construction uses the affine Trace get property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage6StrictDeterministic/AffineTrace.lean#L65-L89
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage6StrictDeterministic/AffineTrace.lean#L65-L89

import Definitions.hex_a8.hex_62.Def_V7_StrictStatements
import Definitions.hex_08.hex_4c.Def_V7_Proofs_Stage6StrictDeterministic_AffineTrace
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
attribute [local simp] O3.lpNorm_neg
attribute [local simp] O3.lpNorm_zero
attribute [local simp] O3.lpPower_neg
attribute [local simp] O3.lpPower_zero
attribute [local simp] O3.pairing_neg_left
attribute [local simp] O3.pairing_neg_right


set_option autoImplicit true
open V7 V7.Stage6StrictDeterministic

theorem V7.Stage6StrictDeterministic.affineTrace_get (method : StrictLocalMethod) (eps : ℝ)
    (n t : ℕ) (ht : t < n) :
    (affineTrace method eps n).get
        ⟨t, by simpa using ht⟩ =
      (strictAffineOracle eps method.x0).observe
        (causalQuery method t (affineTrace method eps t)) := by sorry
