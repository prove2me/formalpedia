-- Prove2me | solution 1 for GlobalTheory.ConjRowAut.iota_data
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-08T01:19:31.562569+00:00
-- url     : https://prove2.me/submissions/5d33e00e-96e2-433e-9b63-9fd3032adb93

import Mathlib
import Definitions.hex_0b.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ThetaIdentityOfMapsAll
import Definitions.hex_f2.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ChainParSucc
import Definitions.hex_d2.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__DiscreteSeriesClassificationIff_9075060b63dba916
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_1f.hex_ef.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_KerJoinS
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_5b.hex_55.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_HermitianFormUnitaryOneOne
import Definitions.hex_11.hex_0f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_EvalTOnto
import Definitions.hex_8d.hex_06.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_EvalTOntoRep
import Definitions.hex_3d.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PiCongrLeftUpdate
import Definitions.hex_ce.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ConjIntertwinerPointValueSobolevContinuousStatement
import Definitions.hex_16.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ConjugateEvaluationMapIntertwinesRealPlacesStatement
import Definitions.hex_de.hex_42.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicTransportMeasureThird
import Definitions.hex_b8.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CuspidalFrame
import Definitions.hex_9e.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HeightBoundByInfinityNorm
import Definitions.hex_a2.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdelicIdentificationRespectsRealFinite
import Definitions.hex_ac.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ConjugateIntertwinerValuesSmoothAutomorphic
import Theorems.hex_c1.hex_cd.Thm_GlobalTheory_ConjRowAut_conj_lie
import Theorems.hex_9a.hex_bf.Thm_GlobalTheory_ConjRowAut_exp_conj
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_bd.hex_8d.Thm_Formalism_FourierDecayAlt_P_A6x7_Ind_key
import Theorems.hex_17.hex_74.Thm_Formalism_FourierDecayAlt_P_B2x9_key
import Theorems.hex_21.hex_75.Thm_Formalism_FourierDecayAlt_P_FourTermExpansion_key
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_cc.hex_de.Thm_Formalism_FourierDecayAlt_P_LieListProducts_conj_lie
import Theorems.hex_b9.hex_77.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_key
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_92.hex_47.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_key
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_e3.hex_1d.Thm_Formalism_FourierDecayAlt_P_S3x8_key
import Theorems.hex_76.hex_bd.Thm_Formalism_FourierDecayAlt_P_StandardCharacterExists_key
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_68.hex_87.Thm_Formalism_FourierDecayAlt_P_Ux4_conj_lie
import Theorems.hex_6a.hex_e2.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_Orb_key
import Theorems.hex_3b.hex_c3.Thm_Formalism_FourierDecayAlt_P_WordNormLpLemmas_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_42.hex_7f.Thm_Formalism_IndefR_Cx_CxData_HeckeRowsC_key
import Theorems.hex_30.hex_58.Thm_Formalism_IndefR_Cx_CxData_HeckeWC_key
import Theorems.hex_99.hex_87.Thm_Formalism_IndefR_RationalEmbedding_iota_rat
import Theorems.hex_43.hex_81.Thm_Formalism_IndefR_RationalEmbedding_iota_symm_isBridge
import Theorems.hex_07.hex_a4.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_TTyp_key
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_c5.hex_fb.Thm_GlobalTheory_Core_Mi_SeeReal_isAtTau_atTau
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_d5.hex_2c.Thm_GlobalTheory_IotaReal_infMat_of_mem_GfC
import Theorems.hex_bd.hex_56.Thm_GlobalTheory_IotaReal_isAtTau_atTau
import Theorems.hex_5c.hex_b6.Thm_GlobalTheory_IotaReal_map_thetaV_gen
import Theorems.hex_97.hex_11.Thm_GlobalTheory_IotaReal_ofHAFin_eq_one
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_dd.hex_6a.Thm_GlobalTheory_RepSmooth_conj_lie
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_2d.hex_35.Thm_GlobalTheory_TauNorm_exp_dOp_le
import Theorems.hex_22.hex_3c.Thm_GlobalTheory_TauNorm_sum_le_normInf
import Theorems.hex_69.hex_c5.Thm_GlobalTheory_TauNorm_uMat_ne_zero
import Theorems.hex_b9.hex_df.Thm_PI_ET_HornW_exp_conj
import Theorems.hex_73.hex_94.Thm_PI_ET_HornW_key
import Theorems.hex_ad.hex_e3.Thm_PI_StabSplit_UnipW_key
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
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.AutomorphicEvaluation Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.Core.Rk GlobalTheory.Core.Mi
open scoped TensorProduct InnerProductSpace Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ConjRowAut
namespace GlobalTheory.ConjRowAut
theorem _root_.solution {D : D7} (θ : InfFam D) (hθ : IsInfFam θ)
    (hexp : ∀ τ, ∀ Y ∈ lieAt (D.sp.Y 0) τ, ∀ t : ℝ, NormedSpace.exp (t • Y) ∈ Formalism.QuantumDeterminants.UH (gramAt D (D.sp.Y 0) τ))
    (I : AutInst) (h : I = Formalism.L2.SG.InstExistsPf.instOf D) :
    let ι := (Formalism.IndefR.RationalEmbedding.iota D).trans (castGA h.symm)
    (∀ k ∈ GQ (D.sp.Y 0), ι k ∈ I.GFset) ∧ (∀ k ∈ GfC (D.sp.Y 0), (ι k).1 = 1) ∧
    (∀ k ∈ GinfC (D.sp.Y 0), (ι k).2 = 1) ∧
    (∀ v E, Formalism.REAL.inG (I.ε v) E → ∃ τ, ∃ Y ∈ lieAt (D.sp.Y 0) τ, ∀ t : ℝ,
      (ι (oneP θ (D.sp.Y 0) τ Y t)).2 = 1 ∧ uMat ((ι (oneP θ (D.sp.Y 0) τ Y t)).1 v) = NormedSpace.exp (t • E) ∧
        ∀ w, w ≠ v → uMat ((ι (oneP θ (D.sp.Y 0) τ Y t)).1 w) = 1) ∧
    (1 ≤ I.n → ∀ v, ∃ c : ℝ, 0 ≤ c ∧ ∀ g, Real.exp (GlobalTheory.Count.dOp (uMat ((ι g).1 v))) ≤ c * normInf θ (D.sp.Y 0) g) := by
  intro ι
  subst h
  have key : ∀ k, (∀ v, uMat ((ι k).1 v) = Formalism.L2.SG.AdBridge.ofHAInf (Formalism.L2.SG.InstExistsPf.instOf D) k v) ∧
      (Formalism.L2.SG.InstExistsPf.instOf D).fmat (ι k).2 = Formalism.L2.SG.AdBridge.ofHAFin _ k := by
    intro k
    have := Formalism.IndefR.RationalEmbedding.iota_symm_isBridge D (Formalism.IndefR.RationalEmbedding.iota D k)
    have e := (Formalism.IndefR.RationalEmbedding.iota D).symm_apply_apply k
    exact ⟨fun v => (this.1 v).trans (congrArg (fun z => Formalism.L2.SG.AdBridge.ofHAInf (Formalism.IndefR.RationalEmbedding.inst D) z v) e),
      this.2.trans (congrArg (Formalism.L2.SG.AdBridge.ofHAFin (Formalism.IndefR.RationalEmbedding.inst D)) e)⟩
  have hinf : ∀ k v, uMat ((ι k).1 v) = ((Formalism.L2.SG.InstExistsPf.instOf D).P v)⁻¹ *
      Formalism.MainNotions.StandardLattice.infMat (Formalism.L2.SG.InstExistsPf.instOf D).cm.sig (Formalism.L2.SG.InstExistsPf.instOf D).J
        (θ ((Formalism.L2.Host.tauPl D).symm v)) k * (Formalism.L2.SG.InstExistsPf.instOf D).P v := fun k v =>
    ((key k).1 v).trans (congrArg (fun M => ((Formalism.L2.SG.InstExistsPf.instOf D).P v)⁻¹ * M *
      (Formalism.L2.SG.InstExistsPf.instOf D).P v)
      (GlobalTheory.IotaReal.map_thetaV_gen (Formalism.L2.SG.InstExistsPf.instOf D) v (θ ((Formalism.L2.Host.tauPl D).symm v)) (hθ _) k))
  have hPu := (Formalism.L2.SG.InstExistsPf.instOf D).P_unit
  have hd : ∀ v, IsUnit ((Formalism.L2.SG.InstExistsPf.instOf D).P v).det := fun v =>
    (Matrix.isUnit_iff_isUnit_det _).1 (hPu v)
  have hsnd : ∀ k ∈ GinfC (D.sp.Y 0), (ι k).2 = 1 := by
    intro k hk
    apply Subtype.ext
    apply Units.ext
    refine (key k).2.trans (GlobalTheory.IotaReal.ofHAFin_eq_one _ _ ?_)
    have e3 : (finHom (D.sp.Y 0) k).val = 1 := by
      rw [show finHom (D.sp.Y 0) k = 1 from hk]; rfl
    ext i j
    exact congrFun (congrFun e3 i) j
  refine ⟨fun k hk => (Formalism.IndefR.RationalEmbedding.iota_rat D k).1 hk, fun k hk => ?_, hsnd, fun v E hE => ?_, fun hn v => ?_⟩
  · funext v
    apply Subtype.ext
    apply Units.ext
    show uMat ((ι k).1 v) = 1
    rw [hinf k v]
    have e : Formalism.MainNotions.StandardLattice.infMat (Formalism.L2.SG.InstExistsPf.instOf D).cm.sig (Formalism.L2.SG.InstExistsPf.instOf D).J
        (θ ((Formalism.L2.Host.tauPl D).symm v)) k = 1 := GlobalTheory.IotaReal.infMat_of_mem_GfC k hk _
    rw [e, Matrix.mul_one, Matrix.nonsing_inv_mul _ (hd v)]
  · have hY : (Formalism.L2.SG.InstExistsPf.instOf D).P v * E * ((Formalism.L2.SG.InstExistsPf.instOf D).P v)⁻¹ ∈
        lieAt (D.sp.Y 0) ((Formalism.L2.Host.tauPl D).symm v) :=
      conj_lie (hPu v) ((Formalism.L2.SG.InstExistsPf.instOf D).P_spec v) hE
    refine ⟨_, _, hY, fun t => ?_⟩
    have hat := GlobalTheory.IotaReal.isAtTau_atTau θ hθ _ _ (hexp _ _ hY t)
    refine ⟨hsnd _ hat.1, ?_, fun w hw => ?_⟩
    · refine (hinf _ v).trans (Eq.trans ?_ (exp_conj (hPu v) E t))
      exact congrArg (fun M : Matrix (Fin (Formalism.L2.SG.InstExistsPf.instOf D).n) (Fin (Formalism.L2.SG.InstExistsPf.instOf D).n) ℂ => ((Formalism.L2.SG.InstExistsPf.instOf D).P v)⁻¹ * M *
        (Formalism.L2.SG.InstExistsPf.instOf D).P v) hat.2.1
    · refine (hinf _ w).trans ?_
      refine (congrArg (fun M : Matrix (Fin (Formalism.L2.SG.InstExistsPf.instOf D).n) (Fin (Formalism.L2.SG.InstExistsPf.instOf D).n) ℂ => ((Formalism.L2.SG.InstExistsPf.instOf D).P w)⁻¹ * M *
        (Formalism.L2.SG.InstExistsPf.instOf D).P w) (hat.2.2 _ fun e => hw ((Formalism.L2.Host.tauPl D).symm.injective e))).trans ?_
      show ((Formalism.L2.SG.InstExistsPf.instOf D).P w)⁻¹ * (1 : Matrix (Fin (Formalism.L2.SG.InstExistsPf.instOf D).n) (Fin (Formalism.L2.SG.InstExistsPf.instOf D).n) ℂ) * (Formalism.L2.SG.InstExistsPf.instOf D).P w = 1
      rw [Matrix.mul_one, Matrix.nonsing_inv_mul _ (hd w)]
  · obtain ⟨c, hc0, hc⟩ := GlobalTheory.TauNorm.exp_dOp_le ((Formalism.L2.SG.InstExistsPf.instOf D).P v)⁻¹
      ((Formalism.L2.SG.InstExistsPf.instOf D).P v)
    refine ⟨c, hc0, fun g => ?_⟩
    have h0 := GlobalTheory.TauNorm.uMat_ne_zero _ hn (ι g) v
    rw [hinf g v] at h0 ⊢
    exact (hc _ h0).trans (mul_le_mul_of_nonneg_left (GlobalTheory.TauNorm.sum_le_normInf θ g _) hc0)
end GlobalTheory.ConjRowAut
