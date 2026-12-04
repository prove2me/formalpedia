-- Prove2me | Theorems.hex_24.hex_96.Thm_GlobalTheory_CompanionTheory_RgExhDec_DegreeP_eig_mod
-- name    : GlobalTheory.CompanionTheory.RgExhDec.DegreeP.eig_mod
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T01:04:12.438844+00:00
-- url     : https://prove2.me/theorems/2496ee13-39e4-51ad-8c55-b7e7c73a68e9
-- title:
--   Degree P: eig mod
-- statement:
--   The Degree P construction uses the eig mod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/JacquetDegree.lean#L621-L645
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/JacquetDegree.lean#L621-L645

import Mathlib
import Definitions.hex_b2.hex_a5.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_InfinitesimalCharacterPaths_TensDecomp
import Definitions.hex_6a.hex_15.Def_GroundTheory_IdeleRoots_ConstantFrames_GaugeExistence_QdetSub
import Definitions.hex_7f.hex_32.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_JacquetDegree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Polynomial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgExhDec GlobalTheory.CompanionTheory.RgExhDec.DegreeP
open CompanionTheory.RgExh CompanionTheory.RgExh.Dec CompanionTheory.RgExh.Dec.J Formalism.REAL ReciprocityTheory.ChartRestriction.DS GlobalTheory.SmGL
variable {n : ℕ} {X : GMod n} {A : Matrix (Fin n) (Fin n) ℂ}

theorem GlobalTheory.CompanionTheory.RgExhDec.DegreeP.eig_mod (B : GradBasis A) (χ : Fin n → ℂ) (W' : Submodule ℂ (Module.Dual ℂ X.V))
    {φ : Module.Dual ℂ X.V} {L : Fin n → Fin 3} (hL : IsLabel B.j L)
    (h : ∀ i Y, φ ∘ₗ Qb X B i Y - plab χ L i Y • φ ∈ W') :
    φ ∘ₗ actM X.E A - (deg χ L - (rhoA A : ℂ)) • φ ∈ W' := by sorry
