-- Prove2me | Theorems.hex_00.hex_1e.Thm_GlobalTheory_CompanionTheory_CoefFilt_famFilt
-- name    : GlobalTheory.CompanionTheory.CoefFilt.famFilt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T00:52:19.062181+00:00
-- url     : https://prove2.me/theorems/001ec884-3ecd-5121-b4ef-37d5fd30f35d
-- title:
--   Coef Filt: fam Filt
-- statement:
--   The Coef Filt construction uses the fam Filt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/FamilyFiltration.lean#L268-L282
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/FamilyFiltration.lean#L268-L282

import Mathlib
import Definitions.hex_b2.hex_a5.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_InfinitesimalCharacterPaths_TensDecomp
import Definitions.hex_35.hex_b5.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_NilpotentOdeFirstStatement
import Definitions.hex_c3.hex_72.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_NilpotentOdeSecondStatement
import Definitions.hex_6e.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapStarMul
import Definitions.hex_ad.hex_e4.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_MemUnitaryGroupIffMulConjTranspose
import Definitions.hex_d3.hex_4f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_FamilyFiltration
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
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CoefFilt
open CompanionTheory.RgExh CompanionTheory.RgExh.Dec CompanionTheory.RgExh.Dec.J ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.CoefFilt.famFilt : CompanionTheory.RgExh.Dec.J.FamFilt := by sorry
