-- Prove2me | Theorems.hex_02.hex_85.Thm_GlobalTheory_CompanionTheory_RgStartOne_degree_eq
-- name    : GlobalTheory.CompanionTheory.RgStartOne.degree_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T11:14:13.653696+00:00
-- url     : https://prove2.me/theorems/0285a32d-874d-5be3-a71c-3dfb35b034c6
-- title:
--   Rg Start One: degree eq
-- statement:
--   The Rg Start One construction uses the degree eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/JacquetInitial.lean#L753-L769
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/JacquetInitial.lean#L753-L769

import Mathlib
import Definitions.hex_b2.hex_a5.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_InfinitesimalCharacterPaths_TensDecomp
import Definitions.hex_13.hex_09.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_PolynomialNilpotentPath
import Definitions.hex_61.hex_c2.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HasCharSub
import Definitions.hex_ab.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsEvalAtOfMem
import Definitions.hex_44.hex_7b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_JacquetInitial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgStartOne
open CompanionTheory.RgExh CompanionTheory.RgExh.Dec CompanionTheory.RgExh.Dec.J Formalism.REAL ReciprocityTheory.ChartRestriction.DS GlobalTheory.SmGL GlobalTheory.CompanionTheory.RgTransport

theorem GlobalTheory.CompanionTheory.RgStartOne.degree_eq (n j : ℕ) (hj : ∑ i, dims n j i = n) (c0 c2 : ℂ) :
    (-(c0 - (dims n j 0 : ℂ) * (((dims n j 0 : ℂ) - 1) / 2 - (modExp (fun i => Fin (dims n j i)) 0 : ℂ) / 2) +
      (dims n j 0 : ℂ) * ((dims n j 0 : ℂ) - 1) / 2) +
      (c2 - (dims n j 2 : ℂ) * (((dims n j 2 : ℂ) - 1) / 2 - (modExp (fun i => Fin (dims n j i)) 2 : ℂ) / 2) +
      (dims n j 2 : ℂ) * ((dims n j 2 : ℂ) - 1) / 2)) = c2 - c0 - (j : ℂ) * ((n : ℂ) - j) := by sorry
