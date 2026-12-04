-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutSE.sob1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:15:35.769881+00:00
-- url     : https://prove2.me/submissions/b5a92347-4c31-40d3-9c1e-53133edf507a

import Definitions.hex_df.hex_2a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSEJSliceCut
import Definitions.hex_25.hex_03.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SpectralSobolevSecondOrder
import Theorems.hex_bd.hex_8d.Thm_Formalism_FourierDecayAlt_P_A6x7_Ind_key
import Theorems.hex_58.hex_1b.Thm_Formalism_FourierDecayAlt_P_A6x8_Near_pow
import Theorems.hex_77.hex_5c.Thm_Formalism_FourierDecayAlt_P_AdicNeighbourhood_Near_pow
import Theorems.hex_17.hex_74.Thm_Formalism_FourierDecayAlt_P_B2x9_key
import Theorems.hex_14.hex_fc.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Pr_mono
import Theorems.hex_2c.hex_26.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_add
import Theorems.hex_3c.hex_c9.Thm_Formalism_FourierDecayAlt_P_CapelliCoordinates_Sup_add
import Theorems.hex_e8.hex_6a.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_add
import Theorems.hex_24.hex_93.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_mono
import Theorems.hex_4b.hex_d6.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_sub
import Theorems.hex_21.hex_75.Thm_Formalism_FourierDecayAlt_P_FourTermExpansion_key
import Theorems.hex_a8.hex_67.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_add
import Theorems.hex_8a.hex_08.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_MemM_add
import Theorems.hex_a2.hex_f2.Thm_Formalism_FourierDecayAlt_P_JFxE_Rep_mono
import Theorems.hex_b9.hex_77.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_key
import Theorems.hex_a3.hex_12.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_const_mul
import Theorems.hex_cf.hex_30.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_add
import Theorems.hex_1f.hex_08.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_IsPolyS_add
import Theorems.hex_4c.hex_b4.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_Bd_mono
import Theorems.hex_ae.hex_fc.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_Cl_mono
import Theorems.hex_a2.hex_8f.Thm_Formalism_FourierDecayAlt_P_Mx3_mono
import Theorems.hex_c1.hex_4c.Thm_Formalism_FourierDecayAlt_P_Mx4_mono
import Theorems.hex_65.hex_44.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_add
import Theorems.hex_c1.hex_05.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_const_mul
import Theorems.hex_7d.hex_8d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_add
import Theorems.hex_a4.hex_ae.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_sub
import Theorems.hex_5b.hex_a6.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_add
import Theorems.hex_1d.hex_54.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_sub
import Theorems.hex_0d.hex_25.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_add
import Theorems.hex_f7.hex_c0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_sub
import Theorems.hex_92.hex_47.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_key
import Theorems.hex_b2.hex_ac.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_add
import Theorems.hex_9d.hex_96.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CW_add
import Theorems.hex_e0.hex_37.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_add
import Theorems.hex_02.hex_c4.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_sub
import Theorems.hex_e4.hex_16.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_mono
import Theorems.hex_6a.hex_6a.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_pow
import Theorems.hex_d4.hex_bd.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_sub
import Theorems.hex_2f.hex_dc.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mono
import Theorems.hex_ea.hex_4b.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_sub
import Theorems.hex_dd.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_add
import Theorems.hex_61.hex_ae.Thm_Formalism_FourierDecayAlt_P_Qx2_LL_add
import Theorems.hex_b7.hex_48.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_add
import Theorems.hex_1c.hex_aa.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_add
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_81.hex_78.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_add
import Theorems.hex_fc.hex_8e.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_sub
import Theorems.hex_60.hex_43.Thm_Formalism_FourierDecayAlt_P_Qx6_IntJ_add
import Theorems.hex_a1.hex_c1.Thm_Formalism_FourierDecayAlt_P_Qx6_IntJ_sub
import Theorems.hex_43.hex_49.Thm_Formalism_FourierDecayAlt_P_Qx6_IntQ_add
import Theorems.hex_73.hex_3c.Thm_Formalism_FourierDecayAlt_P_Qx6_IntQ_sub
import Theorems.hex_8c.hex_3d.Thm_Formalism_FourierDecayAlt_P_Qx7_AllP_mono
import Theorems.hex_ff.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx7_Rep_add
import Theorems.hex_37.hex_a1.Thm_Formalism_FourierDecayAlt_P_Qx7_WD_add
import Theorems.hex_36.hex_c4.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_add
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_e3.hex_1d.Thm_Formalism_FourierDecayAlt_P_S3x8_key
import Theorems.hex_76.hex_bd.Thm_Formalism_FourierDecayAlt_P_StandardCharacterExists_key
import Theorems.hex_e0.hex_d0.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_add
import Theorems.hex_85.hex_8b.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_mono
import Theorems.hex_b8.hex_10.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_sub
import Theorems.hex_c5.hex_7d.Thm_Formalism_FourierDecayAlt_P_TLA_W4_key
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_e7.hex_66.Thm_Formalism_FourierDecayAlt_P_Ux5_EB_mono
import Theorems.hex_6a.hex_e2.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_Orb_key
import Theorems.hex_3b.hex_c3.Thm_Formalism_FourierDecayAlt_P_WordNormLpLemmas_key
import Theorems.hex_54.hex_61.Thm_P2M_UpperTheory_Reformulated_B_OneParameterGroupDifferentiableAtZero_main__3d69916e5d32
import Theorems.hex_64.hex_82.Thm_P2M_UpperTheory_Reformulated_B_Qi39_det_norm_le__ef491038fe38
import Theorems.hex_ad.hex_e3.Thm_PI_StabSplit_UnipW_key
import Theorems.hex_a1.hex_dc.Thm_PI_UnitaryCorollaryDerivatives_LatticeLocalGlobalTheory_Good_sub
import Theorems.hex_69.hex_02.Thm_PI_UnitaryGroupMassFormula_UsCompose_Bd_mono
import Theorems.hex_31.hex_37.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_sub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology Set
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
namespace Formalism.FourierDecayAlt.P.CutSE
theorem _root_.solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {a b : ℝ} (hab : a < b) {φ φ' : ℝ → E}
    (hd : ∀ x ∈ Icc a b, HasDerivAt φ (φ' x) x) (hc : ContinuousOn φ' (Icc a b))
    {x : ℝ} (hx : x ∈ Icc a b) :
    ‖φ x‖ ^ 2 ≤ 2 / (b - a) * (∫ y in Icc a b, ‖φ y‖ ^ 2) + 8 * (b - a) * ∫ y in Icc a b, ‖φ' y‖ ^ 2 := by
  have hL : 0 < b - a := sub_pos.2 hab
  have hφc : ContinuousOn φ (Icc a b) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hi1 : IntegrableOn (fun y => ‖φ y‖ ^ 2) (Icc a b) :=
    (hφc.norm.pow 2).integrableOn_compact isCompact_Icc
  have hi2 : IntegrableOn (fun y => ‖φ' y‖ ^ 2) (Icc a b) :=
    (hc.norm.pow 2).integrableOn_compact isCompact_Icc
  have hi3 : IntegrableOn (fun y => ‖φ' y‖) (Icc a b) := hc.norm.integrableOn_compact isCompact_Icc
  have hconst : ∀ c : ℝ, IntegrableOn (fun _ : ℝ => c) (Icc a b) := fun c =>
    continuousOn_const.integrableOn_compact isCompact_Icc
  have hvol : volume.real (Icc a b) = b - a := by
    rw [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal hL.le]
  set P := ∫ y in Icc a b, ‖φ' y‖ with hP
  set Q := ∫ y in Icc a b, ‖φ' y‖ ^ 2 with hQ
  set A := ∫ y in Icc a b, ‖φ y‖ ^ 2 with hA
  have hQ0 : 0 ≤ Q := setIntegral_nonneg measurableSet_Icc fun y _ => sq_nonneg _
  have hdiff : ∀ y ∈ Icc a b, ‖φ x - φ y‖ ≤ P := by
    intro y hy
    have hsub : uIcc y x ⊆ Icc a b := uIcc_subset_Icc hy hx
    have hftc : ∫ t in y..x, φ' t = φ x - φ y :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => hd t (hsub ht))
        ((hc.mono hsub).intervalIntegrable)
    rw [← hftc]
    refine intervalIntegral.norm_integral_le_integral_norm_uIoc.trans ?_
    exact setIntegral_mono_set hi3 (Filter.Eventually.of_forall fun _ => norm_nonneg _)
      (Filter.Eventually.of_forall (uIoc_subset_uIcc.trans hsub))
  have hpt : ∀ y ∈ Icc a b, ‖φ x‖ ^ 2 ≤ 2 * ‖φ y‖ ^ 2 + 2 * P ^ 2 := by
    intro y hy
    have h1 : ‖φ x‖ ≤ ‖φ y‖ + P := by
      have := norm_sub_norm_le (φ x) (φ y)
      linarith [hdiff y hy]
    have h0 : 0 ≤ ‖φ x‖ := norm_nonneg _
    nlinarith [mul_self_le_mul_self h0 h1, sq_nonneg (‖φ y‖ - P)]
  have hmono : ∫ _ in Icc a b, ‖φ x‖ ^ 2 ≤ ∫ y in Icc a b, (2 * ‖φ y‖ ^ 2 + 2 * P ^ 2) :=
    setIntegral_mono_on (hconst _) ((hi1.const_mul 2).add (hconst _)) measurableSet_Icc hpt
  rw [setIntegral_const, hvol, smul_eq_mul, integral_add (hi1.const_mul 2) (hconst _),
    integral_const_mul, setIntegral_const, hvol, smul_eq_mul] at hmono
  have hPQ : P ^ 2 ≤ (b - a) * Q := by
    have hnn : 0 ≤ ∫ y in Icc a b, (‖φ' y‖ - P / (b - a)) ^ 2 :=
      setIntegral_nonneg measurableSet_Icc fun y _ => sq_nonneg _
    have hexp : ∫ y in Icc a b, (‖φ' y‖ - P / (b - a)) ^ 2 =
        Q - 2 * (P / (b - a)) * P + (b - a) * (P / (b - a)) ^ 2 := by
      have hfun : (fun y => (‖φ' y‖ - P / (b - a)) ^ 2) =
          fun y => ‖φ' y‖ ^ 2 - 2 * (P / (b - a)) * ‖φ' y‖ + (P / (b - a)) ^ 2 := by
        funext y
        ring
      rw [hfun, integral_add (f := fun y => ‖φ' y‖ ^ 2 - 2 * (P / (b - a)) * ‖φ' y‖)
        (g := fun _ => (P / (b - a)) ^ 2) (by exact hi2.sub (hi3.const_mul (2 * (P / (b - a))))) (hconst _),
        integral_sub (f := fun y => ‖φ' y‖ ^ 2) (g := fun y => 2 * (P / (b - a)) * ‖φ' y‖) hi2
          (hi3.const_mul (2 * (P / (b - a)))), integral_const_mul, setIntegral_const, hvol, smul_eq_mul]
    rw [hexp] at hnn
    have hsimp : Q - 2 * (P / (b - a)) * P + (b - a) * (P / (b - a)) ^ 2 = Q - P ^ 2 / (b - a) := by
      field_simp
      ring
    rw [hsimp, sub_nonneg, div_le_iff₀ hL] at hnn
    linarith
  have key : (b - a) * ‖φ x‖ ^ 2 ≤ 2 * A + (b - a) * (2 * ((b - a) * Q)) := by
    nlinarith [mul_le_mul_of_nonneg_left hPQ (by positivity : (0 : ℝ) ≤ 2 * (b - a))]
  have hx2 : ‖φ x‖ ^ 2 ≤ (2 * A + (b - a) * (2 * ((b - a) * Q))) / (b - a) := by
    rw [le_div_iff₀ hL]
    linarith
  have he : (2 * A + (b - a) * (2 * ((b - a) * Q))) / (b - a) = 2 / (b - a) * A + 2 * (b - a) * Q := by
    field_simp
  rw [he] at hx2
  nlinarith [mul_nonneg hL.le hQ0]
end Formalism.FourierDecayAlt.P.CutSE
