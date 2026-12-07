-- Prove2me | solution 1 for GlobalTheory.SqStepArith.factor_ram
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:07:49.558491+00:00
-- url     : https://prove2.me/submissions/af0edd89-5b55-42ce-a1bd-95f3ec8a3cfa

import Mathlib
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_62.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RatInOfUnit
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_82.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NegIdxOfIsStd
import Definitions.hex_f7.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseFits
import Definitions.hex_e6.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GSEqZeroOfLt
import Definitions.hex_c1.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RamificationIdxEqOneOfIsSquare
import Definitions.hex_24.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMulPowIntegral
import Definitions.hex_3b.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsSplitChartSplitChart
import Definitions.hex_99.hex_3e.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_CentralInvolutionRing
import Definitions.hex_7e.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EpsMulOfCondExp
import Definitions.hex_d7.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussMulUnram
import Definitions.hex_60.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuedUnifAt
import Definitions.hex_96.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalGaussSumIntegerDvdResidueCardPow
import Definitions.hex_62.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaFactorNonzero
import Definitions.hex_b8.hex_22.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LevelCharactersUnramifiedOffLevelPlaces
import Definitions.hex_76.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BasePlaceCharacterFactor
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_66.hex_cc.Thm_GlobalTheory_GaussDiv_gauss_dvd_pow
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_76.hex_72.Thm_GlobalTheory_SqStepArith_eps_mul_of_condExp
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Theta IsDedekindDomain NumberField Finset
open Formalism.DivisionValues (vw)
open Formalism.L2.Host (HChar)
open GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.FunObj.SqNum GlobalTheory.RowTest
open GlobalTheory.CMVal (IsHeckeL)
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (Tri)
open GlobalTheory.SqTop
open GlobalTheory.ConstRatio (NegIdx Factor)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Chars Base stepFac chrW eps idealVal gauss unifAt PsiUnr)
open GlobalTheory GlobalTheory.SqStepArith
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
namespace GlobalTheory.SqStepArith
theorem _root_.solution {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ)
    (ψ : AddChar (AF F) ℂ) {v : HeightOneSpectrum (𝓞 F)} (ν₀ ξ : (Fv F v)ˣ →* ℂˣ) (s : (Fv F v)ˣ) (z : ℤ) (c : ℕ)
    (hc0 : condExp ν₀ = c) (hc1 : condExp (ν₀ * ξ) = c) (h1 : 1 ≤ c) (hψ : PsiUnr ψ v)
    (hcont0 : Continuous (fun x : (Fv F v)ˣ => (ν₀ x : ℂ))) (hcont1 : Continuous (fun x : (Fv F v)ˣ => ((ν₀ * ξ) x : ℂ)))
    (hun0 : ∀ x, ‖(ν₀ x : ℂ)‖ = 1) (hun1 : ∀ x, ‖((ν₀ * ξ) x : ℂ)‖ = 1)
    (hr0 : ∀ x : (Fv F v)ˣ, (x : Fv F v) ∈ v.adicCompletionIntegers F →
      ((x⁻¹ : (Fv F v)ˣ) : Fv F v) ∈ v.adicCompletionIntegers F → (ν₀ x : ℂ) ∈ Set.range σ)
    (hr1 : ∀ x : (Fv F v)ˣ, (x : Fv F v) ∈ v.adicCompletionIntegers F →
      ((x⁻¹ : (Fv F v)ˣ) : Fv F v) ∈ v.adicCompletionIntegers F → ((ν₀ * ξ) x : ℂ) ∈ Set.range σ)
    (hζ : ∀ ζ : ℂ, ζ ^ (Ideal.absNorm v.asIdeal ^ c) = 1 → ζ ∈ Set.range σ)
    (h0 : (((ν₀ * ξ) s : ℂˣ) : ℂ) * eps ψ (ν₀ * ξ) z ≠ 0) :
    ∃ g g' : 𝓞 K, g ∣ ((Ideal.absNorm v.asIdeal : ℕ) : 𝓞 K) ^ c ∧ g' ∣ ((Ideal.absNorm v.asIdeal : ℕ) : 𝓞 K) ^ c ∧
      ((ν₀ s : ℂˣ) : ℂ) * eps ψ ν₀ z =
        (((ξ (s * unifAt v ^ c))⁻¹ : ℂˣ) : ℂ) * (σ (g : K) / σ (g' : K)) * ((((ν₀ * ξ) s : ℂˣ) : ℂ) * eps ψ (ν₀ * ξ) z) := by
  obtain ⟨g, g₁, hg, hgg⟩ := GlobalTheory.GaussDiv.gauss_dvd_pow σ ψ v ν₀ hψ hcont0 hun0 (hc0 ▸ h1) hr0 (hc0 ▸ hζ)
  obtain ⟨g', g₁', hg', hgg'⟩ := GlobalTheory.GaussDiv.gauss_dvd_pow σ ψ v (ν₀ * ξ) hψ hcont1 hun1 (hc1 ▸ h1) hr1 (hc1 ▸ hζ)
  have he := eps_mul_of_condExp ψ ν₀ ξ s z (hc1.trans hc0.symm)
  have hG1 : gauss ψ (ν₀ * ξ) ≠ 0 := by
    intro h; apply h0; unfold eps; rw [h]; ring
  refine ⟨g, g', ⟨g₁, by rw [hgg, hc0]⟩, ⟨g₁', by rw [hgg', hc1]⟩, ?_⟩
  rw [hg, hg', ← hc0]
  calc _ = ((ν₀ s : ℂˣ) : ℂ) * eps ψ ν₀ z * gauss ψ (ν₀ * ξ) / gauss ψ (ν₀ * ξ) := (mul_div_cancel_right₀ _ hG1).symm
    _ = _ := by rw [he]; ring
end GlobalTheory.SqStepArith
