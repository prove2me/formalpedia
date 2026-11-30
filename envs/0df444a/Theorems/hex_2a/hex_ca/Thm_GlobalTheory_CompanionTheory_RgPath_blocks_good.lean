-- Prove2me | Theorems.hex_2a.hex_ca.Thm_GlobalTheory_CompanionTheory_RgPath_blocks_good
-- name    : GlobalTheory.CompanionTheory.RgPath.blocks_good
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-30T16:40:48.257152+00:00
-- url     : https://prove2.me/theorems/2aca6270-9c5b-55fe-8eb2-9ed54de4813e
-- title:
--   Rg Path: blocks good
-- statement:
--   The Rg Path construction uses the blocks good property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/GoodPathReplicate.lean#L80-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/GoodPathReplicate.lean#L80-L136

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

theorem GlobalTheory.CompanionTheory.RgPath.blocks_good (χ : Fin n → ℂ) (m : Fin n → ℕ) (f : Fin n → ℝ)
    (hf : ∀ a, f a = (χ a).re + m a)
    (hmono : ∀ a b, (χ a).re < (χ b).re → m a ≤ m b) (l : List (Fin n)) :
    ∀ χ' : Fin n → ℂ, l.Pairwise (fun a b => f b < f a) → (∀ r, r ∈ l → χ' r = χ r) →
      (∀ r, r ∉ l → χ' r = χ r + m r) → (∀ r, r ∉ l → ∀ a ∈ l, f a < f r) →
      GoodPath χ' (blocks m l) ∧ pathEnd χ' (blocks m l) = fun a => χ a + m a := by sorry
