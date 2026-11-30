-- Prove2me | solution 1 for PositivityTheory.Xgn.ModelPushforward.loc_facts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:41:45.876539+00:00
-- url     : https://prove2.me/submissions/23539503-b498-426f-838d-e2a562d72959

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
import Theorems.hex_9a.hex_f1.Thm_PositivityTheory_Xgn_ModelPushforward_ord_ringEquiv
import Theorems.hex_ff.hex_f7.Thm_PositivityTheory_Xgn_ModelPushforward_Setup_exists_equiv
import Theorems.hex_aa.hex_85.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_length_localizedQuot_ne_top_a831a4f25617
import Theorems.hex_ba.hex_a5.Thm_PositivityTheory_Xgn_A_s_divcyclehomloc_homLocRingLocal
import Theorems.hex_d1.hex_03.Thm_PositivityTheory_Xgn_t_s_divcyclehomloc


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
namespace PositivityTheory.Xgn.ModelPushforward
theorem _root_.solution {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {φ : MRing ι O →+* L} {P W : Ideal (MRing ι O)} (S : Setup φ P {W}) {c : K → ℕ}
    {f g : MRing ι O} (hf : IsMultiHomog f c) (hfP : f ∉ P)
    (hW : W ∈ (P ⊔ Ideal.span {f}).minimalPrimes) (hg : IsMultiHomog g c) (hgW : g ∉ W)
    (hα : φ f / φ g ∈ loc φ {W}) :
    IsLocalRing (loc φ {W}) ∧ IsNoetherianRing (loc φ {W}) ∧ ringKrullDim (loc φ {W}) = 1 ∧
      Ring.ord (loc φ {W}) ⟨_, hα⟩ = ((divCycle P f W).toNat : ℕ∞) := by
  have := S.mp.isPrime
  have hrel := (S.mpW W rfl).relevant
  obtain ⟨e, he⟩ := S.exists_equiv
  obtain ⟨h1, h2, h3⟩ := A_s_divcyclehomloc.homLocRingLocal O K ι P S.mp c f hf hfP W hW hrel
  have hz : qm P f / qm P g ∈ homLocRing P W := Subring.subset_closure ⟨c, f, g, hf, hg, hgW, rfl⟩
  have h4 := t_s_divcyclehomloc O K ι P S.mp c f hf hfP W hW hrel g hg hgW hz
  refine ⟨e.isLocalRing, isNoetherianRing_of_ringEquiv _ e,
    (ringKrullDim_eq_of_ringEquiv e).symm.trans h3, ?_⟩
  have e1 : (⟨_, hα⟩ : loc φ {W}) = e ⟨_, hz⟩ := Subtype.ext (he ⟨_, hz⟩ f g c hf hg hgW rfl).symm
  rw [e1, ord_ringEquiv]
  have : W.IsPrime := hW.1.1
  have htop : multAt (P ⊔ Ideal.span {f}) W ≠ ⊤ := length_localizedQuot_ne_top _ W hW
  unfold divCycle
  rw [dif_pos ⟨hW, hrel⟩, Int.toNat_natCast, ENat.coe_toNat htop]
  exact h4.symm
end PositivityTheory.Xgn.ModelPushforward
