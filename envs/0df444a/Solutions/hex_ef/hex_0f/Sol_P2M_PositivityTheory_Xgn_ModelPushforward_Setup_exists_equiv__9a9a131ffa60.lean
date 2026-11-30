-- Prove2me | solution 1 for P2M_PositivityTheory_Xgn_ModelPushforward_Setup_exists_equiv__9a9a131ffa60
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:21:49.387461+00:00
-- url     : https://prove2.me/submissions/ffdb6659-88f9-42dc-8dd2-787233424f87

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
import Theorems.hex_75.hex_49.Thm_PositivityTheory_Xgn_ModelPushforward_exists_ev
import Theorems.hex_17.hex_be.Thm_PositivityTheory_Xgn_ModelPushforward_Setup_prime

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
  {φ : MRing ι R →+* L} {𝒲 : Set (Ideal (MRing ι R))} {P : Ideal (MRing ι R)}
omit [Fintype K] [∀ k, Fintype (ι k)]
namespace PositivityTheory.Xgn.ModelPushforward
namespace Setup
theorem _root_.solution {W : Ideal (MRing ι R)} (S : Setup φ P {W}) {L₀ : Type} [Field L₀]
    {φ₀ : MRing ι R →+* L₀} (S₀ : Setup φ₀ P {W}) :
    ∃ e : loc φ₀ {W} ≃+* loc φ {W}, ∀ (z : loc φ₀ {W}) F G, Rep φ₀ {W} z F G →
      (e z : L) = φ F / φ G := by
  have hW := Set.mem_singleton W
  obtain ⟨e, he⟩ := exists_ev (φ := φ₀) S.prime φ
    (fun F b hF h => (S.ker F b hF).mpr ((S₀.ker F b hF).mp h))
    (fun G b hG _ h => S.ne hW hG (h W hW))
  have hmem : ∀ z, e z ∈ loc φ {W} := by
    intro z
    obtain ⟨F, G, h⟩ := (mem_loc S.prime).mp z.2
    obtain ⟨b, hF, hG⟩ := h.hom
    exact Rep.mem (F := F) (G := G) ⟨⟨b, hF, hG⟩, S.ne hW hG (h.avoid W hW), h.avoid, he z F G h⟩
  have hinj : Function.Injective e := by
    refine (injective_iff_map_eq_zero e).mpr fun z hz => ?_
    obtain ⟨F, G, h⟩ := (mem_loc S.prime).mp z.2
    obtain ⟨b, hF, hG⟩ := h.hom
    rw [he z F G h, div_eq_zero_iff] at hz
    have hF0 := (S.ker F b hF).mp (hz.resolve_right (S.ne hW hG (h.avoid W hW)))
    apply Subtype.ext
    rw [h.eq, (S₀.ker F b hF).mpr hF0, zero_div]
    rfl
  have hbij : Function.Bijective (e.codRestrict (loc φ {W}) hmem) := by
    refine ⟨fun a b h => hinj (congrArg Subtype.val h), fun z => ?_⟩
    obtain ⟨F, G, h⟩ := (mem_loc S.prime).mp z.2
    obtain ⟨b, hF, hG⟩ := h.hom
    have h' : Rep φ₀ {W} _ F G := ⟨h.hom, S₀.ne hW hG (h.avoid W hW), h.avoid, rfl⟩
    exact ⟨⟨_, h'.mem⟩, Subtype.ext ((he ⟨_, h'.mem⟩ F G h').trans h.eq.symm)⟩
  exact ⟨RingEquiv.ofBijective _ hbij, he⟩
end Setup
end PositivityTheory.Xgn.ModelPushforward
