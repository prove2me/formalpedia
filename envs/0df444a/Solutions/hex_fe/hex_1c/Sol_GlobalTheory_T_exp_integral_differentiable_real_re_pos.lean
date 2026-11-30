-- Prove2me | solution 1 for GlobalTheory.T.exp_integral_differentiable_real_re_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T01:24:41.477817+00:00
-- url     : https://prove2.me/submissions/4948cb26-f081-44fe-8800-dede70b59b4b

import Mathlib
import Definitions.hex_35.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExpIntegralEntireRealPos
import Mathlib
import Definitions.hex_ed.hex_34.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExpIntegralEntireRealPosStatement
import Theorems.hex_3f.hex_bf.Thm_GlobalTheory_exp_integral_entire_real_pos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {X : Type} [MeasurableSpace X] (ν : Measure X) (f t : X → ℝ), Measurable f → Measurable t → (∀ y, 0 ≤ f y) →
    Integrable f ν → (∃ R : ℝ, ∀ y, f y ≠ 0 → |t y| ≤ R) →
    Differentiable ℂ (fun s : ℂ => ∫ y, (f y : ℂ) * Complex.exp (s * t y) ∂ν) ∧
    ∀ r : ℝ, (∫ y, (f y : ℂ) * Complex.exp (r * t y) ∂ν).im = 0 ∧
      (0 < ∫ y, f y ∂ν → 0 < (∫ y, (f y : ℂ) * Complex.exp (r * t y) ∂ν).re) := by
  first | exact @GlobalTheory.exp_integral_entire_real_pos | exact GlobalTheory.exp_integral_entire_real_pos | (intros; apply GlobalTheory.exp_integral_entire_real_pos <;> assumption)
end _root_.GlobalTheory.T
