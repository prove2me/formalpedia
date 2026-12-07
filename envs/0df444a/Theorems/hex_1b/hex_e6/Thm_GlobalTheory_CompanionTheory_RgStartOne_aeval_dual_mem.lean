-- Prove2me | Theorems.hex_1b.hex_e6.Thm_GlobalTheory_CompanionTheory_RgStartOne_aeval_dual_mem
-- name    : GlobalTheory.CompanionTheory.RgStartOne.aeval_dual_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T11:14:28.295135+00:00
-- url     : https://prove2.me/theorems/1be62ca9-2533-5811-8081-ff66bf8b7c40
-- title:
--   Rg Start One: aeval dual mem
-- statement:
--   The Rg Start One construction uses the aeval dual mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/JacquetInitial.lean#L367-L398
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/JacquetInitial.lean#L367-L398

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
open Polynomial

theorem GlobalTheory.CompanionTheory.RgStartOne.aeval_dual_mem {V : Type} [AddCommGroup V] [Module ℂ V] (W' : Submodule ℂ (Module.Dual ℂ V))
    (T : Module.End ℂ V) (hT : T ∈ stabD W') (φ : Module.Dual ℂ V) (z : ℂ) (hz : T.dualMap φ - z • φ ∈ W')
    (r : ℂ[X]) : (aeval T r).dualMap φ - r.eval z • φ ∈ W' := by sorry
