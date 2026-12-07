-- Prove2me | Theorems.hex_31.hex_de.Thm_GlobalTheory_TransInvSchwartz_fourier_compSubConst
-- name    : GlobalTheory.TransInvSchwartz.fourier_compSubConst
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T10:56:44.137002+00:00
-- url     : https://prove2.me/theorems/31de7ba5-248c-5185-ae01-ef6cc5182adc
-- title:
--   Trans Inv Schwartz: fourier comp Sub Const
-- statement:
--   The Trans Inv Schwartz construction uses the fourier comp Sub Const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TranslationInvariantSchwartzUnique.lean#L10-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TranslationInvariantSchwartzUnique.lean#L10-L20

import Mathlib
import Definitions.hex_45.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrPApply
import Definitions.hex_76.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzFunctionalDependsOnValueAtZeroStatement
import Definitions.hex_d7.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslationInvariantSchwartzUnique
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped FourierTransform SchwartzMap InnerProductSpace
open MeasureTheory
open GlobalTheory GlobalTheory.TransInvSchwartz

theorem GlobalTheory.TransInvSchwartz.fourier_compSubConst {n : ℕ} (h : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (w ξ : EuclideanSpace ℝ (Fin n)) :
    𝓕 (SchwartzMap.compSubConstCLM ℂ w h) ξ = GlobalTheory.ArchSch.ech ⟪w, ξ⟫_ℝ * 𝓕 h ξ := by sorry
