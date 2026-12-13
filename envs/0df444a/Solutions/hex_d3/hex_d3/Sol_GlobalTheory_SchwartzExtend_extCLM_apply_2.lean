-- Prove2me | solution 2 for GlobalTheory.SchwartzExtend.extCLM_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:36:33.046486+00:00
-- url     : https://prove2.me/submissions/ad0509cd-0bbc-44a0-8a79-7d464bc77e3d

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
theorem solution {Y F₁ F₂ : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    (L₁ : Y →L[ℝ] F₁) (L₂ : Y →L[ℝ] F₂) (hL : ∀ y, ‖y‖ ≤ ‖L₁ y‖ + ‖L₂ y‖) (χ : 𝓢(F₂, ℂ))
    (φ : 𝓢(F₁, ℂ)) (y : Y) : extCLM L₁ L₂ hL χ φ y = φ (L₁ y) * χ (L₂ y) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold extCLM; first | rfl | simp_all | ring | omega | grind | aesop)
