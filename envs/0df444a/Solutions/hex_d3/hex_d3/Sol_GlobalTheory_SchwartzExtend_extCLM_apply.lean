-- Prove2me | solution 1 for GlobalTheory.SchwartzExtend.extCLM_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:05:47.263421+00:00
-- url     : https://prove2.me/submissions/3d81c4d8-2e94-4c46-90a5-01e835920e34

import Mathlib
import Definitions.hex_04.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormIteratedFDerivSchwartzCompClmLe
import Definitions.hex_43.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzExtensionFromSubspace

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped SchwartzMap ContDiff
noncomputable section
open GlobalTheory GlobalTheory.SchwartzExtend
namespace GlobalTheory.SchwartzExtend
theorem _root_.solution {Y F₁ F₂ : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    (L₁ : Y →L[ℝ] F₁) (L₂ : Y →L[ℝ] F₂) (hL : ∀ y, ‖y‖ ≤ ‖L₁ y‖ + ‖L₂ y‖) (χ : 𝓢(F₂, ℂ))
    (φ : 𝓢(F₁, ℂ)) (y : Y) : extCLM L₁ L₂ hL χ φ y = φ (L₁ y) * χ (L₂ y) := rfl
end GlobalTheory.SchwartzExtend
