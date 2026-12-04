-- Prove2me | Theorems.hex_3d.hex_fa.Thm_GlobalTheory_CompanionTheory_RgExhDec_DegreeP_SS_weight
-- name    : GlobalTheory.CompanionTheory.RgExhDec.DegreeP.SS_weight
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T01:03:32.169803+00:00
-- url     : https://prove2.me/theorems/3dfac826-8ebb-5fdb-89fc-6a2058b0c4c8
-- title:
--   Degree P: SS weight
-- statement:
--   The Degree P construction uses the SS weight property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/JacquetDegree.lean#L216-L232
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/JacquetDegree.lean#L216-L232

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

theorem GlobalTheory.CompanionTheory.RgExhDec.DegreeP.SS_weight (F : Filt X A) (c : ℝ) {Y : Matrix (Fin n) (Fin n) ℂ} {k : ℤ} (hk : 0 ≤ k)
    (hw : A * Y - Y * A = (k : ℂ) • Y) {ψ : Module.Dual ℂ X.V} (hψ : ψ ∈ SS F c) :
    ψ ∘ₗ actM X.E Y ∈ SS F c := by sorry
