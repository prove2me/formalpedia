-- Prove2me | solution 1 for PositivityTheory.Xgn.ModelPushforward.Setup.isLocalization
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:40:46.37771+00:00
-- url     : https://prove2.me/submissions/bc8560aa-c307-4246-83c3-34ea654d66c2

import Mathlib
import Definitions.hex_d0.hex_18.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TrivFlagMod
import Definitions.hex_8d.hex_29.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_FlagMinor
import Definitions.hex_64.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_PluckerCoord
import Definitions.hex_0d.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBundles
import Definitions.hex_44.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_SameGenericSymm
import Definitions.hex_cd.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_OfSteps
import Definitions.hex_4e.hex_57.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpVerticalFibre
import Definitions.hex_85.hex_d6.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PGenericProjClosureDim
import Definitions.hex_60.hex_6c.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PGenericProjClosureDivisor
import Definitions.hex_5a.hex_52.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PGenericDimGe
import Definitions.hex_35.hex_1f.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PFiniteBirationalLength
import Definitions.hex_f0.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PDivCycleFiniteSupport
import Definitions.hex_df.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_ContractRelevant
import Definitions.hex_de.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_PSemilocalFiniteRank
import Definitions.hex_14.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ProjectionFormulaDegree
import Definitions.hex_0d.hex_25.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XSDivcyclehomloc
import Definitions.hex_7e.hex_1d.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ModelPushforwardFibreDegree
import Theorems.hex_17.hex_be.Thm_PositivityTheory_Xgn_ModelPushforward_Setup_prime
import Theorems.hex_5c.hex_2d.Thm_PositivityTheory_Xgn_ModelPushforward_Setup_clear
import Theorems.hex_74.hex_25.Thm_PositivityTheory_Xgn_ModelPushforward_isLocalization_subring

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.CompanionTheory.Ar.Num GroundTheory.Heights₂.Heights.NumbersDVR
open ReciprocityTheory.ChartRestriction.G.Geo (ChartBundle chartRing)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg mcIdeal chartMon joinCoord bcCoord pullDeg liftVar fnField ck rootNum SameGeneric LatLE IsPull IsPullBC IsSubQuot QuotIso IsFrobPres FlagModel modelDeg)
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.ModelPushforward
noncomputable section
variable {R : Type} [CommRing R] {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type}
  [∀ k, Fintype (ι k)] {L : Type} [Field L]
variable {φ : MRing ι R →+* L} {𝒲 : Set (Ideal (MRing ι R))}
variable {P : Ideal (MRing ι R)}
omit [∀ k, Fintype (ι k)]
namespace PositivityTheory.Xgn.ModelPushforward
namespace Setup
theorem _root_.solution (S : Setup φ P 𝒲) {W : Ideal (MRing ι R)} (hW : W ∈ 𝒲)
    {𝔪 : Ideal (loc φ 𝒲)} [𝔪.IsPrime] (hv : IsVan φ 𝒲 W 𝔪) :
    letI := (Subring.inclusion (loc_anti (φ := φ) (Set.singleton_subset_iff.mpr hW))).toAlgebra
    IsLocalization.AtPrime (loc φ {W}) 𝔪 := by
  refine isLocalization_subring _ 𝔪 (fun s hs => ?_) (fun z hz => ?_)
  · obtain ⟨F, G, hr⟩ := (mem_loc S.prime).mp s.2
    obtain ⟨b, hF, hG⟩ := hr.hom
    have hFW : F ∉ W := fun h => hs ((hv _ F G hr).mpr h)
    have hF0 := S.ne hW hF hFW
    have hinv : Rep φ {W} _ G F := ⟨⟨b, hG, hF⟩, hF0, fun _ h => h ▸ hFW, rfl⟩
    refine ⟨_, hinv.mem, ?_⟩
    rw [hr.eq, div_mul_div_cancel₀ hr.ne, div_self hF0]
  · obtain ⟨F, G, hr⟩ := (mem_loc (S.single hW).prime).mp hz
    obtain ⟨b, hF, hG⟩ := hr.hom
    obtain ⟨u, H, hu, -, hc⟩ := S.clear b (S.mpW W hW)
    refine ⟨⟨_, (hc F hF).mem⟩, ⟨_, (hc G hG).mem⟩, fun h => ?_, ?_⟩
    · exact ((S.prime W hW).mem_or_mem ((hv ⟨_, (hc G hG).mem⟩ _ _ (hc G hG)).mp h)).elim
        (hr.avoid W rfl) hu
    · change z * (φ (G * u) / φ H) = φ (F * u) / φ H
      rw [hr.eq, map_mul, map_mul, ← mul_div_assoc, ← mul_assoc, div_mul_cancel₀ _ hr.ne]
end Setup
end PositivityTheory.Xgn.ModelPushforward
