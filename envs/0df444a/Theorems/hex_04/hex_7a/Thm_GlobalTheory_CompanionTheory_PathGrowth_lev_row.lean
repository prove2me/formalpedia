-- Prove2me | Theorems.hex_04.hex_7a.Thm_GlobalTheory_CompanionTheory_PathGrowth_lev_row
-- name    : GlobalTheory.CompanionTheory.PathGrowth.lev_row
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T15:59:18.890861+00:00
-- url     : https://prove2.me/theorems/047a97e2-2f68-5cad-9dd0-74b94cec4378
-- title:
--   Path Growth: lev row
-- statement:
--   The Path Growth construction uses the lev row property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/GrowthStatement.lean#L73-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/GrowthStatement.lean#L73-L85

import Mathlib
import Definitions.hex_1f.hex_5a.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_HilbertSchmidtDecay_HaarExists
import Definitions.hex_76.hex_d4.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_GrowthStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory Matrix
open scoped ENNReal InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PathGrowth
open CompanionTheory.RgExh CompanionTheory.RgExh.Dec CompanionTheory.RgExh.Dec.L ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.PathGrowth.lev_row (ε : Fin n → Bool) (m : ℕ) (f : Fin n → Matrix (Fin n) (Fin n) ℂ → ℂ)
    (hf : ∀ i, Lev ε m (f i)) (j : Fin n) : Lev ε (m + 1) fun g => ∑ i, g j i * f i g := by sorry
