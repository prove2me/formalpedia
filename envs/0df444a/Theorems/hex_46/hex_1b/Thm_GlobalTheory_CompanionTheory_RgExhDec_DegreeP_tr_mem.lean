-- Prove2me | Theorems.hex_46.hex_1b.Thm_GlobalTheory_CompanionTheory_RgExhDec_DegreeP_tr_mem
-- name    : GlobalTheory.CompanionTheory.RgExhDec.DegreeP.tr_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T01:04:10.505646+00:00
-- url     : https://prove2.me/theorems/461b128f-7363-5b2a-b4c2-a24670761633
-- title:
--   Degree P: tr mem
-- statement:
--   The Degree P construction uses the tr mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/JacquetDegree.lean#L497-L535
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/JacquetDegree.lean#L497-L535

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

theorem GlobalTheory.CompanionTheory.RgExhDec.DegreeP.tr_mem (B : GradBasis A) (χ : Fin n → ℂ) (W' : Submodule ℂ (Module.Dual ℂ X.V))
    {φ : Module.Dual ℂ X.V} {L : Fin n → Fin 3} (hL : IsLabel B.j L)
    (h : ∀ i Y, φ ∘ₗ Qb X B i Y - plab χ L i Y • φ ∈ W') (i : Fin 3) :
    φ ∘ₗ trB X B i - (∑ s ∈ univ.filter (fun s => L s = i), χ s +
      (dims n B.j i : ℂ) * (modExp (fun i => Fin (dims n B.j i)) i : ℂ) / 2) • φ ∈ W' := by sorry
