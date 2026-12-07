-- Prove2me | solution 1 for GlobalTheory.ArchRec.exists_real
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T01:49:26.341513+00:00
-- url     : https://prove2.me/submissions/412411cd-7680-451f-b60a-76aff0068502

import Mathlib
import Definitions.hex_e8.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_L2UnitaryRepresentationData
import Definitions.hex_8f.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRealPlaceThetaObjectsTheoremARPartsStatement
import Definitions.hex_08.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaModelsAreCoverDiscreteSeriesOfHarishChandraStatement
import Definitions.hex_ad.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsUniformRealThetaIntertwinerChainStepStatement
import Definitions.hex_c2.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DiscreteSeriesIntegrableCoefficientProjectorStatement
import Definitions.hex_69.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LowestTypePositiveAndDecays
import Definitions.hex_56.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PolarCoordinatesUnitaryPQDoubleCoverStatement
import Definitions.hex_c2.hex_14.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HighestWeightTensor
import Definitions.hex_35.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SymmetrisationInjective
import Definitions.hex_fb.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockOperatorsLieRepresentationCommuteStatement
import Definitions.hex_02.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockDualPairSwapSymmetry
import Definitions.hex_49.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockPolynomialsLocallyFiniteRationalWeights
import Definitions.hex_b2.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowestKTypesJointShapeBlockUnitary
import Definitions.hex_dc.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockVectorsAdaptedBasisUnitarySubstitutionStatement
import Definitions.hex_cd.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFockPolynomialIsoGradedIsometryStatement
import Definitions.hex_16.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockVectorsAtOneRealPlaceOverVacuumStatement
import Definitions.hex_93.hex_53.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LieAlgebrasAtPlaceActFockVectorsByFockOperatorsStatement
import Definitions.hex_02.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockVectorsRealPlaceActAsFockPolynomialsStatement
import Definitions.hex_f0.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RealPlaceGroupsActUnitarilyWeaklyOnThetaStatement
import Definitions.hex_2a.hex_72.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsSignCompatibleNumberingDecreasingEnumeratiStatement
import Definitions.hex_e0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DiscreteSeriesModelParamShiftedWeightOfCoverDiscStatement
import Definitions.hex_38.hex_04.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsKFiniteIsometryDiscreteSeriesModelDetCoverStatement
import Definitions.hex_fc.hex_12.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DiscreteSeriesModelIsometryUnitHighestVectorIffStatement
import Definitions.hex_06.hex_98.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaCorrespondenceModelsOfCoversRealPlaceStatement
import Definitions.hex_5e.hex_25.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockJointHarmonicVectorsIffPolynomialsStatement
import Definitions.hex_1b.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaCorrespondencePairingLawOfTensorLawStatement
import Definitions.hex_d7.hex_09.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaCorrespondenceTensorLawBothOrdersOfCoversStatement
import Definitions.hex_84.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ZetaIntegralModelOfCoverStatement
import Definitions.hex_84.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockVectorsMatrixCoefficientsEqFockRepresentatioStatement
import Definitions.hex_f1.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SignCompatibleNumberingOfWittTowerLowerStatement
import Definitions.hex_01.hex_06.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplittingHeckeCharExistsArchimedeanExponentStatement
import Definitions.hex_a6.hex_53.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NoThetaMapModelsOfNoPairingCoversStatement
import Definitions.hex_36.hex_22.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NoInvariantThetaPairingOfNoTensorIntertwinerStatement
import Definitions.hex_fa.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NoThetaTensorIntertwinerLowerTowerMembersStatement
import Definitions.hex_4d.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaChainStepCentredBlockParametersStatement
import Definitions.hex_b4.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DefiniteSourcePairCentredBlockParametersStatement
import Definitions.hex_39.hex_44.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RealThetaIntertwinersProportionalOfHarishChandraStatement
import Definitions.hex_f9.hex_14.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LowestKTypeFockMapExistsOfDiscreteSeriesStatement
import Definitions.hex_a8.hex_77.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormSumWordCombinationCoefficientsLeStatement
import Definitions.hex_a3.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LowestKTypeFockMapHarmonicOfDiscreteSeriesStatement
import Definitions.hex_bc.hex_36.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DiscreteSeriesHarishChandraModuleAdmissible
import Theorems.hex_df.hex_02.Thm_GlobalTheory_ArchRec_Side_comp
import Theorems.hex_9d.hex_00.Thm_GlobalTheory_ArchRec_L2UnitaryRepresentationData_comp
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_db.hex_df.Thm_GlobalTheory_FiltrationEquivalenceRelation_KSt_inf
import Theorems.hex_f8.hex_c1.Thm_GlobalTheory_FockAnalytic_OneStep_comp
import Theorems.hex_10.hex_27.Thm_GlobalTheory_IsSaturatedSubmodule_inf
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_5d.hex_5d.Thm_GlobalTheory_SW_TensVac_Good_vac
import Theorems.hex_57.hex_f2.Thm_GlobalTheory_SplitCentral_hinj
import Theorems.hex_83.hex_a2.Thm_GlobalTheory_T_exists_fockPolynomialIso_graded_isometry
import Theorems.hex_c8.hex_be.Thm_GlobalTheory_T_fockVectors_adaptedBasis_unitary_substitution
import Theorems.hex_ac.hex_12.Thm_GlobalTheory_T_fockVectors_at_one_realPlace_over_vacuum
import Theorems.hex_91.hex_f0.Thm_GlobalTheory_T_fockVectors_realPlace_act_as_fockPolynomials
import Theorems.hex_0b.hex_db.Thm_GlobalTheory_T_lieAlgebrasAtPlace_act_fockVectors_by_fockOperators
import Theorems.hex_7f.hex_ab.Thm_GlobalTheory_T_realPlaceGroups_act_unitarily_weakly_on_theta
import Theorems.hex_09.hex_27.Thm_P2M_GlobalTheory_JointHarm_Minor_what__15a22b439849
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum
open Formalism.IndefR.Mult (DSModel dualPar parA parB)
open Formalism.MainNotions.SchurIrreducible (AdmGK ARi ARiiiUp ARiiiDown ARiiiLine DiscreteSeriesBlattner admQ5)
open GlobalTheory.IndefiniteRowSideFullHecke.ThetaSourceAction hiding Mat
open GlobalTheory.IndefiniteRowSideFullHecke.BarMatrix (SignCompat plainMat barMat)
open GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting (fockIp)
open GlobalTheory.Chain (signed)
open GlobalTheory.Chain.RealIt (LPol locS locT IsPolyIso)
open MeasureTheory Matrix
open scoped TensorProduct InnerProductSpace ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ArchRec
variable {D : D7}
namespace GlobalTheory.ArchRec
theorem _root_.solution {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D} {S T : HSp D} {χS χT : (AE D)ˣ →* Circle}
    {ω : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)} {τ : D.what₂.Tau} (hω : IsWeilDatumO ψ S T χS χT ω)
    {aS aT : ℚ} (hS : HasInfExp D χS τ aS) (hT : HasInfExp D χT τ aT) {sS frS εS sT frT εT}
    (fS : IsFrameOf (gramAt D S τ) sS εS frS) (fT : IsFrameOf (gramAt D T τ) sT εT frT) {BS BT f}
    (hf : IsFockAt ψ θ S T τ sS sT BS BT f) {p q r s : ℕ} {e : Ix p q ≃ Fin S.rank} {e' : Ix r s ≃ Fin T.rank}
    (he : SignCompat εS e) (he' : SignCompat εT e') :
    ∃ κ, Reads (gramAt D S τ) (gramAt D T τ) (actSrc θ ω τ) (actTgt θ ω τ) (ptAt ψ θ S T τ sS sT BS BT f) (IsIp S T)
      (phiFr frS true e) (phiFr frT false e') aT aS κ := by
  have hψ : IsStdChar D ψ (-1) := hω.std
  obtain ⟨ς, hςg, -, hςpt⟩ := GlobalTheory.T.fockVectors_adaptedBasis_unitary_substitution D ψ θ S T τ hψ hf.inf sS frS εS sT frT εT fS fT BS BT hf.onS hf.onT
  obtain ⟨κ₀, hκp, hκg, hκip⟩ := GlobalTheory.T.exists_fockPolynomialIso_graded_isometry p q r s S.rank T.rank εS εT e e' he he'
  have hL := GlobalTheory.T.lieAlgebrasAtPlace_act_fockVectors_by_fockOperators D ψ θ S T χS χT ω τ hf.inf hω aS aT hS hT sS frS εS sT frT εT fS fT f hf.theta hf.vac
  obtain ⟨hth, hrest⟩ := GlobalTheory.T.fockVectors_at_one_realPlace_over_vacuum D ψ θ S T τ hψ hf.inf sS frS εS sT frT εT fS fT f hf.theta hf.vac
  obtain ⟨hinj, hfis⟩ := hrest hf.ne
  let L : LPol T.rank S.rank →ₗ[ℂ] (WO S T → ℂ) :=
    pureTensorL (fun k : Fin T.rank × Fin S.rank => aPlus (heisO ψ S T) θ τ (cplxO sS sT) (unitMap frS⁻¹ frT⁻¹ k.1 k.2)) f
  have hLpt : ∀ P, L P = ptAt ψ θ S T τ sS sT frS⁻¹ frT⁻¹ f P := fun P => rfl
  obtain ⟨hs1, hs2⟩ := GlobalTheory.T.fockVectors_realPlace_act_as_fockPolynomials D ψ θ S T ω τ hf.inf sS frS εS sT frT εT fS fT aS aT L hinj hL p q r s e e' he he' κ₀ hκp
  have hσ := hςpt f hf.theta
  refine ⟨ς.trans κ₀, hςg.trans hκg, hs1.comp ς hσ, hs2.comp ς hσ, ?_⟩
  rintro ip ⟨μ, 𝓕, hμ, h𝓕, rfl⟩
  obtain ⟨N, hN⟩ := hfis μ 𝓕 hμ h𝓕
  obtain ⟨Θ, hΘ1, hΘ2⟩ := GlobalTheory.T.realPlaceGroups_act_unitarily_weakly_on_theta D ψ θ S T χS χT ω τ hf.inf hω frS εS frT εT aS aT L hth hL μ 𝓕 hμ h𝓕
  refine ⟨N, Θ, ⟨hN.1, fun P Q => ?_⟩, hΘ1.comp ς hσ, hΘ2.comp ς hσ⟩
  rw [hσ P, hσ Q, hN.2, LinearEquiv.trans_apply, LinearEquiv.trans_apply, hκip]
  rfl
end GlobalTheory.ArchRec
