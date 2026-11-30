-- Prove2me | Theorems.hex_1a.hex_0b.Thm_GlobalTheory_CompanionTheory_RgPath_num
-- name    : GlobalTheory.CompanionTheory.RgPath.num
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-30T16:40:58.859291+00:00
-- url     : https://prove2.me/theorems/1a0bfda4-0fd9-52c7-b320-276828aea411
-- title:
--   Rg Path: num
-- statement:
--   The Rg Path construction uses the num property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/GoodPathReplicate.lean#L138-L296
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/GoodPathReplicate.lean#L138-L296

import Mathlib
import Definitions.hex_9a.hex_b6.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_SimpleDistinctness_ScalarCharacterOfL2Embedding
import Definitions.hex_00.hex_fd.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_GoodPathReplicate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset CompanionTheory.RgExh
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgPath
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.RgPath.num (χ : Fin n → ℂ) (B : ℝ) : ∃ C δ : ℝ, 0 < δ ∧ ∀ N₀ : ℝ, ∃ (m : Fin n → ℕ) (N : ℝ),
    N₀ ≤ N ∧ (∀ a b, (χ a).re < (χ b).re → m a ≤ m b) ∧ (∀ a, 1 ≤ m a) ∧ 0 < N ∧
    FarLabels χ (fun a => χ a + (m a : ℂ)) B ∧
    (∀ a b, a ≠ b → δ * N ≤ |((χ a).re + m a) - ((χ b).re + m b)|) ∧
    ∀ a, |(χ a).re + m a| ≤ C * N ∧ |(χ a).im| ≤ C := by sorry
