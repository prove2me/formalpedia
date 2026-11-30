-- Prove2me | Theorems.hex_3d.hex_f6.Thm_GlobalTheory_contDiffAt_gram_of_im_form_const
-- name    : GlobalTheory.contDiffAt_gram_of_im_form_const
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T01:44:38.535499+00:00
-- url     : https://prove2.me/theorems/3df6650f-5917-4a61-883c-540cb96732de
-- title:
--   Global Theory: cont Diff At gram of im form const
-- statement:
--   The Global Theory construction uses the cont Diff At gram of im form const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContDiffAtGramOfImFormConst.lean#L41-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContDiffAtGramOfImFormConst.lean#L41-L110

import Mathlib
import Definitions.hex_72.hex_76.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LeTwoMulOfForallScale
import Definitions.hex_92.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffAtGramOfImFormConst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open scoped ContDiff
noncomputable section
open GlobalTheory

theorem GlobalTheory.contDiffAt_gram_of_im_form_const (g m : ℕ) (J : Type)
    (ζ : J → (Fin m → ℂ) → (Fin g → ℂ)) (H : (Fin m → ℂ) → Matrix (Fin g) (Fin g) ℂ)
    (b₀ : Fin m → ℂ) (hζ : ∀ j, ContDiffAt ℝ ∞ (ζ j) b₀)
    (hspan : Submodule.span ℝ (Set.range fun j => ζ j b₀) = ⊤)
    (hconst : ∀ j k, ∀ᶠ b in nhds b₀, (HermFrame.form (H b) (ζ j b) (ζ k b)).im =
      (HermFrame.form (H b₀) (ζ j b₀) (ζ k b₀)).im) (i i' : Fin g) :
    ContDiffAt ℝ ∞ (fun b => H b i i') b₀ := by sorry
