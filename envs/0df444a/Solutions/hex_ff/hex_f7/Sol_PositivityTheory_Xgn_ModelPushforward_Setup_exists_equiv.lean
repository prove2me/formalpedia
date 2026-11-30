-- Prove2me | solution 1 for PositivityTheory.Xgn.ModelPushforward.Setup.exists_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:31:08.964537+00:00
-- url     : https://prove2.me/submissions/e7e0e69b-9cf4-4680-b9f4-e2f98ae8556b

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
import Theorems.hex_b2.hex_e9.Thm_PositivityTheory_Xgn_ModelPushforward_qm_eq_zero
import Theorems.hex_ef.hex_0f.Thm_P2M_PositivityTheory_Xgn_ModelPushforward_Setup_exists_equiv__9a9a131ffa60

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
theorem _root_.solution {W : Ideal (MRing ι R)} (S : Setup φ P {W}) [P.IsPrime] :
    ∃ e : homLocRing P W ≃+* loc φ {W}, ∀ (z : homLocRing P W) F G b, IsMultiHomog F b →
      IsMultiHomog G b → G ∉ W → (z : FractionRing (MRing ι R ⧸ P)) = qm P F / qm P G →
      (e z : L) = φ F / φ G := by
  have hW := Set.mem_singleton W
  have hne : ∀ G, G ∉ W → qm P G ≠ 0 := fun G hG h => hG (S.le W hW ((qm_eq_zero P G).mp h))
  have heq : homLocRing P W = loc (qm P) {W} := by
    unfold homLocRing loc
    congr 1
    ext z
    constructor
    · rintro ⟨b, F, G, hF, hG, hGW, rfl⟩
      exact ⟨F, G, ⟨b, hF, hG⟩, hne G hGW, fun _ h => h ▸ hGW, rfl⟩
    · rintro ⟨F, G, h⟩
      obtain ⟨b, hF, hG⟩ := h.hom
      exact ⟨b, F, G, hF, hG, h.avoid W hW, h.eq⟩
  rw [heq]
  obtain ⟨e, he⟩ := S.exists_equiv' (φ₀ := qm P)
    ⟨S.mp, fun F _ _ => qm_eq_zero P F, S.fin, S.mpW, S.le⟩
  exact ⟨e, fun z F G b hF hG hGW hz =>
    he z F G ⟨⟨b, hF, hG⟩, hne G hGW, fun _ h => h ▸ hGW, hz⟩⟩
end Setup
end PositivityTheory.Xgn.ModelPushforward
