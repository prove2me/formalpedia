-- Prove2me | Theorems.hex_2d.hex_d6.Thm_GlobalTheory_PinchDeg_glue_of_subsingleton_right
-- name    : GlobalTheory.PinchDeg.glue_of_subsingleton_right
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:18:04.914672+00:00
-- url     : https://prove2.me/theorems/2dd6ea41-1d37-4980-bbb6-2387cf074f83
-- title:
--   Pinch Deg: glue of subsingleton right
-- statement:
--   The Pinch Deg construction uses the glue of subsingleton right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GlueFlatOverPullbackOfSubsingleton.lean#L42-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GlueFlatOverPullbackOfSubsingleton.lean#L42-L73

import Mathlib
import Definitions.hex_e3.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlueFlatOverPullbackOfSubsingleton
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PinchDeg

theorem GlobalTheory.PinchDeg.glue_of_subsingleton_right (P R₁ R₂ R₀ : CommRingCat.{0}) (f₁ : P ⟶ R₁) (f₂ : P ⟶ R₂)
    (g₁ : R₁ ⟶ R₀) (g₂ : R₂ ⟶ R₀) (hP : IsPullback f₁ f₂ g₁ g₂) [Subsingleton R₀]
    [Subsingleton R₂] (Y₁ : Over (Spec R₁)) (Y₂ : Over (Spec R₂)) (Y₀ : Over (Spec R₀))
    (i₁ : Y₀.left ⟶ Y₁.left) (i₂ : Y₀.left ⟶ Y₂.left) (hY₁ : Flat Y₁.hom) :
    ∃ (Y : Over (Spec P)) (j₁ : Y₁.left ⟶ Y.left) (j₂ : Y₂.left ⟶ Y.left),
      IsPullback j₁ Y₁.hom Y.hom (Spec.map f₁) ∧ IsPullback j₂ Y₂.hom Y.hom (Spec.map f₂) ∧
        Flat Y.hom ∧ IsPushout i₁ i₂ j₁ j₂ := by sorry
