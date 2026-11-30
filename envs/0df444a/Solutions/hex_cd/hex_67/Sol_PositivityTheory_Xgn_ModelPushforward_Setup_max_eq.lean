-- Prove2me | solution 1 for PositivityTheory.Xgn.ModelPushforward.Setup.max_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:49:21.535264+00:00
-- url     : https://prove2.me/submissions/dabd2a7a-a04f-49df-85fc-981cd2063878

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
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b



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
omit [Fintype K] [∀ k, Fintype (ι k)]
namespace PositivityTheory.Xgn.ModelPushforward
namespace Setup
theorem _root_.solution (S : Setup φ P 𝒲) (hne : 𝒲.Nonempty) (𝔪 : 𝒲 → Ideal (loc φ 𝒲))
    (hp : ∀ W, (𝔪 W).IsPrime) (hv : ∀ W, IsVan φ 𝒲 W.1 (𝔪 W)) (M : Ideal (loc φ 𝒲))
    (hM : M.IsMaximal) : ∃ W, M = 𝔪 W := by
  let _ : Fintype 𝒲 := S.fin.fintype
  have hsub : (M : Set (loc φ 𝒲)) ⊆ ⋃ W ∈ ((Finset.univ : Finset 𝒲) : Set 𝒲), (𝔪 W : Set _) := by
    intro z hz
    by_contra hc
    simp only [Finset.coe_univ, Set.mem_univ, Set.iUnion_true, Set.mem_iUnion, not_exists,
      SetLike.mem_coe] at hc
    obtain ⟨F, G, hr⟩ := (mem_loc S.prime).mp z.2
    obtain ⟨b, hF, hG⟩ := hr.hom
    have hFW : ∀ W ∈ 𝒲, F ∉ W := fun W hW h => hc ⟨W, hW⟩ ((hv ⟨W, hW⟩ z F G hr).mpr h)
    have hF0 := S.ne hne.some_mem hF (hFW _ hne.some_mem)
    have hinv : Rep φ 𝒲 _ G F := ⟨⟨b, hG, hF⟩, hF0, hFW, rfl⟩
    refine hM.ne_top (M.eq_top_of_isUnit_mem hz (IsUnit.of_mul_eq_one ⟨_, hinv.mem⟩ ?_))
    apply Subtype.ext
    change (z : L) * (φ G / φ F) = 1
    rw [hr.eq, div_mul_div_cancel₀ hr.ne, div_self hF0]
  obtain ⟨W, -, hle⟩ := (Ideal.subset_union_prime (f := 𝔪) ⟨hne.some, hne.some_mem⟩
    ⟨hne.some, hne.some_mem⟩ (fun W _ _ _ => hp W)).mp hsub
  exact ⟨W, hM.eq_of_le (hp W).ne_top hle⟩
end Setup
end PositivityTheory.Xgn.ModelPushforward
