-- Prove2me | Theorems.hex_39.hex_ef.Thm_GlobalTheory_TorsionForm_FlatSame_main
-- name    : GlobalTheory.TorsionForm.FlatSame.main
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T14:19:47.053738+00:00
-- url     : https://prove2.me/theorems/39ef44e3-e6d9-5afa-b72f-62642537561a
-- title:
--   Flat Same: main
-- statement:
--   The Flat Same construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatDatumUniquenessOnSimplyConnected.lean#L44-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatDatumUniquenessOnSimplyConnected.lean#L44-L53

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_3c.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodMapRigidity
import Definitions.hex_b6.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MetricTranslationPullbackFlat
import Definitions.hex_84.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatDatumUniquenessOnSimplyConnected
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set Matrix GlobalTheory.TorsionForm GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatSame

theorem GlobalTheory.TorsionForm.FlatSame.main : IsometryInv → TranslationInv → ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] (g n : ℕ) (B : Set E) (τ : E → Matrix (Fin g) (Fin g) ℂ), SimplyConnectedSpace B → ∀ (M : Submodule ℤ (Fl g)), (∀ l ∈ M, ∀ l' ∈ M, ∃ k : ℤ, riem l l' = k) → ∀ (j₁ j₂ : Fl g → Pt E g → ℂ) (h₁ h₂ : Pt E g → ℝ), IsDatum B τ M j₁ h₁ → ChernIsFlat B τ h₁ → IsDatum B τ M j₂ h₂ → ChernIsFlat B τ h₂ → ∀ (β : Fin n → E), ∀ b ∈ B, ∀ T : Ext (n + n), IsTorsionForm τ M j₁ h₁ β b T → IsTorsionForm τ M j₂ h₂ β b T := by sorry
