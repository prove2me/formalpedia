-- Prove2me | Theorems.hex_35.hex_96.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_lpPower_uniformSignedPoint
-- name    : V7.Stage5AboveTwoLowerS5A2Envelope.lpPower_uniformSignedPoint
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:12:58.429355+00:00
-- url     : https://prove2.me/theorems/35960132-3a0c-560d-bf63-3d7266284c3d
-- title:
--   Stage5 Above Two Lower S5 A2 Envelope: lp Power uniform Signed Point
-- statement:
--   The Stage5 Above Two Lower S5 A2 Envelope construction uses the lp Power uniform Signed Point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/OptimizerRadius.lean#L43-L73
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/OptimizerRadius.lean#L43-L73

import Definitions.hex_a1.hex_20.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_BaseGradient
import Definitions.hex_e5.hex_48.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_OptimizerRadius
set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open scoped BigOperators
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5AFinalRepair

theorem V7.Stage5AboveTwoLowerS5A2Envelope.lpPower_uniformSignedPoint (data : LowerCompletionData p d T)
    {r : ℝ} (hr : 0 < r)
    (hsteps : ∀ t < T,
      (∀ s < t, data.sigma s ≠ data.sigma t) ∧
      (data.xi t = 1 ∨ data.xi t = -1)) (a : ℝ) :
    O3.lpPower r (uniformSignedPoint data a) =
      (T : ℝ) * |a| ^ r := by sorry
