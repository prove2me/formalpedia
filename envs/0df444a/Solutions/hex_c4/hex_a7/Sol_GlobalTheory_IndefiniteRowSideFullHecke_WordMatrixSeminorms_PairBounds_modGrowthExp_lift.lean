-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.WordMatrixSeminorms.PairBounds.modGrowthExp_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:32:57.2918+00:00
-- url     : https://prove2.me/submissions/d6cda857-cb44-4321-8c31-50adae2fe2fe

import Mathlib
import Definitions.hex_a4.hex_7f.Def_Formalism_LocalToGlobal_IndefiniteReal_OrthogonalComplementCharacterisation
import Definitions.hex_49.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHeightLeTwoMulQuotHeight
import Definitions.hex_c1.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittDecompSymplInclIsotropicInclAnisotropic
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory NumberField
open GlobalTheory.MixModel GlobalTheory.Grow
open scoped TensorProduct NNReal ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.WordMatrixSeminorms
variable {D : D7}
variable {A d : ℕ} {S T : HSp D} {ψ : AddChar (AF D.host.F) ℂ} {om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)}
  {θ : InfFam D} {μ : Measure (WO S T)} {𝓕 : Set (WO S T)}
namespace GlobalTheory.IndefiniteRowSideFullHecke.WordMatrixSeminorms
namespace PairBounds
theorem _root_.solution (H : PairBounds A d ψ om θ μ 𝓕) {f : WO S T → ℂ} (hf : IsThetaFunO ψ S T f)
    {ν : Measure (GA D T)} {𝓖 : Set (GA D T)} (hν : ν.IsHaarMeasure) (h𝓖 : IsFundamentalDomain (GQ T) 𝓖 ν)
    {G : GA D T → ℂ} (hG : RapidMeas T G) : ModGrowthExp S A (lift om ν 𝓖 f G) := by
  obtain ⟨U, hU, hfU⟩ := hf.level
  obtain ⟨C, hC⟩ := H.lift_le U hU
  have h1 := H.semi_ne_top d f hf
  have h2 := H.weight_ne_top ν 𝓖 hν h𝓖 G hG
  refine ⟨(C * semi ψ θ S T μ 𝓕 d f * weightInt A ν 𝓖 G).toReal, fun g => ?_⟩
  have h3 := (hC f hf hfU ν 𝓖 hν h𝓖 G hG g).2
  rw [mul_right_comm] at h3
  have h4 := ENNReal.toReal_mono (ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top h1) h2) ENNReal.ofReal_ne_top) h3
  rwa [toReal_enorm, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_pos (height_pos S g) A).le] at h4
end PairBounds
end GlobalTheory.IndefiniteRowSideFullHecke.WordMatrixSeminorms
