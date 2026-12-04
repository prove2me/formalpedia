-- Prove2me | Theorems.hex_00.hex_8e.Thm_GlobalTheory_CompanionTheory_RgExhDec_DegreeP_extract
-- name    : GlobalTheory.CompanionTheory.RgExhDec.DegreeP.extract
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T01:04:19.541408+00:00
-- url     : https://prove2.me/theorems/008ec02a-e559-52a5-a770-1df0c3b3f494
-- title:
--   Degree P: extract
-- statement:
--   The Degree P construction uses the extract property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/JacquetDegree.lean#L17-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/JacquetDegree.lean#L17-L58

import Mathlib
import Definitions.hex_b2.hex_a5.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_InfinitesimalCharacterPaths_TensDecomp
import Definitions.hex_6a.hex_15.Def_GroundTheory_IdeleRoots_ConstantFrames_GaugeExistence_QdetSub
import Definitions.hex_7f.hex_32.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_JacquetDegree
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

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
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.CompanionTheory.RgExhDec.DegreeP.extract (W' : Submodule ℂ (Module.Dual ℂ V)) (φ : Module.Dual ℂ V) {m : ℕ} (hm : 1 ≤ m)
    (E : Fin m → Fin m → Module.End ℂ V) (a : ℂ) (P : ℂ[X]) (hdeg : P.natDegree = m) (hP : P.Monic)
    (h : ∀ Y : ℂ, φ ∘ₗ qdet E (Y + a) - P.eval Y • φ ∈ W') :
    φ ∘ₗ (∑ k, E k k) - (P.coeff (m - 1) - (m : ℂ) * a + (m : ℂ) * ((m : ℂ) - 1) / 2) • φ ∈ W' := by sorry
