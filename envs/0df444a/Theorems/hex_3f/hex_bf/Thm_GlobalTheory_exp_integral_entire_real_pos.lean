-- Prove2me | Theorems.hex_3f.hex_bf.Thm_GlobalTheory_exp_integral_entire_real_pos
-- name    : GlobalTheory.exp_integral_entire_real_pos
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:26:24.438652+00:00
-- url     : https://prove2.me/theorems/3fbf269f-8e7d-4a65-8988-eb2dee64b8d0
-- title:
--   Global Theory: exp integral entire real pos
-- statement:
--   The Global Theory construction uses the exp integral entire real pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExpIntegralEntireRealPos.lean#L20-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExpIntegralEntireRealPos.lean#L20-L89

import Mathlib
import Definitions.hex_35.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExpIntegralEntireRealPos
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory

theorem GlobalTheory.exp_integral_entire_real_pos {X : Type} [MeasurableSpace X] (ν : Measure X) (f t : X → ℝ)
    (hfm : Measurable f) (htm : Measurable t) (hf0 : ∀ y, 0 ≤ f y)
    (hfi : Integrable f ν) (hR : ∃ R : ℝ, ∀ y, f y ≠ 0 → |t y| ≤ R) :
    Differentiable ℂ (fun s : ℂ => ∫ y, (f y : ℂ) * Complex.exp (s * t y) ∂ν) ∧
    ∀ r : ℝ, (∫ y, (f y : ℂ) * Complex.exp (r * t y) ∂ν).im = 0 ∧
      (0 < ∫ y, f y ∂ν → 0 < (∫ y, (f y : ℂ) * Complex.exp (r * t y) ∂ν).re) := by sorry
