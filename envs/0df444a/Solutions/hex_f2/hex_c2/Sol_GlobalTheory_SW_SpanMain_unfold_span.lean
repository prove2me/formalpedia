-- Prove2me | solution 1 for GlobalTheory.SW.SpanMain.unfold_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T12:26:34.633447+00:00
-- url     : https://prove2.me/submissions/e51e3204-c6e9-477f-a61e-6540f2fefb16

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_0a.hex_03.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_GaussianKernelIntegrableOnThinSlab
import Definitions.hex_9a.hex_38.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SetIntegralCompOfStable
import Definitions.hex_b4.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_MeasurePreservingMulLeft
import Definitions.hex_2c.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_PeriodsLactSymplectic
import Definitions.hex_05.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FiniteClsAndStab
import Definitions.hex_94.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsFamilyInvariantOfFockInner
import Definitions.hex_83.hex_92.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LatticeOperatorCoefficients
import Definitions.hex_e1.hex_47.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsFundamentalDomain
import Definitions.hex_3a.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_KernelIdentity
import Definitions.hex_13.hex_37.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SummableSetIntegralOfSummableNorm
import Definitions.hex_e9.hex_51.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_IsOpenFrames
import Definitions.hex_ef.hex_19.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_IntegrableTsumOfSummableIntegralNorm
import Definitions.hex_c4.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HermitianThetaSeriesSpanBoundedForms
import Theorems.hex_c2.hex_e1.Thm_GlobalTheory_SW_finiteRank_integral_mem_span
import Theorems.hex_b2.hex_79.Thm_GlobalTheory_SW_unfolding_abstract
import Theorems.hex_1f.hex_f6.Thm_GlobalTheory_Up_FreeBall_mono
import Theorems.hex_64.hex_f7.Thm_GlobalTheory_Up_IsPole_mono
import Theorems.hex_0a.hex_b8.Thm_P2M_GlobalTheory_SW_Nbr_Int__symm_b5c59deb8a7e
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_27.hex_8f.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mono
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_f8.hex_c2.Thm_ReciprocityTheory_L2DbarEstimates_norm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.SpanMain
namespace GlobalTheory.SW.SpanMain
theorem _root_.solution (Γ I Y A J : Type) [Group Γ] [Countable Γ] [Countable I] [MeasurableSpace Y]
    [MulAction Γ I] [MulAction Γ Y] [Fintype J] (ν : Measure Y) [SFinite ν]
    (hν : ∀ γ : Γ, MeasurePreserving (fun y : Y => γ • y) ν ν) (D : I → Set Y)
    (hD : ∀ i, MeasurableSet (D i)) (hD' : ∀ i, ∀ᵐ y ∂ν, ∃! γ : Γ, γ • y ∈ D (γ • i))
    (S : Set A) (f : A → I → Y → ℂ) (hf : ∀ a ∈ S, ∀ i, Integrable (f a i) ν)
    (hs : ∀ a ∈ S, Summable fun i => ∫ y, ‖f a i y‖ ∂ν) (e : J → A → ℂ) (t : J → I → Y → ℂ)
    (hk : ∀ a ∈ S, ∀ i, ∀ᵐ y ∂ν, ∑' γ : Γ, f a (γ • i) (γ • y) = ∑ j, e j a * t j i y) :
    ∃ (m : ℕ) (k : Fin m → J) (b : Fin m → ℂ), ∀ a ∈ S,
      ∑' i, ∫ y, f a i y ∂ν = ∑ j, b j * e (k j) a := by
  let k : Fin (Fintype.card J) ≃ J := (Fintype.equivFin J).symm
  have hk' : ∀ a ∈ S, ∀ i, (fun y => ∑' γ : Γ, f a (γ • i) (γ • y)) =ᵐ[ν.restrict (D i)]
      fun y => ∑ j, e (k j) a * t (k j) i y := fun a ha i => by
    refine ae_restrict_of_ae ((hk a ha i).mono fun y hy => ?_)
    exact hy.trans (k.sum_comp fun j => e j a * t j i y).symm
  obtain ⟨b, hb⟩ := finiteRank_integral_mem_span A I Y ν D S _ (fun j => e (k j))
    (fun j => t (k j)) fun a ha => by
      obtain ⟨h1, h2, -⟩ := unfolding_abstract Γ I Y ν hν D hD hD' (f a) (hf a ha) (hs a ha)
      refine ⟨fun i => (h1 i).congr (hk' a ha i), h2.congr fun i => ?_⟩
      exact integral_congr_ae ((hk' a ha i).mono fun y hy => congrArg norm hy)
  refine ⟨_, k, b, fun a ha => ?_⟩
  obtain ⟨-, -, h3⟩ := unfolding_abstract Γ I Y ν hν D hD hD' (f a) (hf a ha) (hs a ha)
  rw [← h3, ← hb a ha]
  exact tsum_congr fun i => integral_congr_ae (hk' a ha i)
end GlobalTheory.SW.SpanMain
