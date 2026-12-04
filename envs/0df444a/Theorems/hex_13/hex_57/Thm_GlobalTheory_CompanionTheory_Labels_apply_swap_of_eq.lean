-- Prove2me | Theorems.hex_13.hex_57.Thm_GlobalTheory_CompanionTheory_Labels_apply_swap_of_eq
-- name    : GlobalTheory.CompanionTheory.Labels.apply_swap_of_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T01:23:42.046345+00:00
-- url     : https://prove2.me/theorems/13579cfb-4eec-5859-8de3-c71eccfde985
-- title:
--   Labels: apply swap of eq
-- statement:
--   The Labels construction uses the apply swap of eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/LabelTracking.lean#L29-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/LabelTracking.lean#L29-L35

import Mathlib
import Definitions.hex_b2.hex_a5.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_InfinitesimalCharacterPaths_TensDecomp
import Definitions.hex_44.hex_60.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_LabelTracking
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Labels
open CompanionTheory.RgExh CompanionTheory.RgExh.Dec.J
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.Labels.apply_swap_of_eq (χ : Fin n → ℂ) {r s : Fin n} (h : χ r = χ s) (i : Fin n) :
    χ i = χ (Equiv.swap r s i) := by sorry
