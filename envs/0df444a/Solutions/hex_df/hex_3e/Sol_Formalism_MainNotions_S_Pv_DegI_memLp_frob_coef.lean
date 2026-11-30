-- Prove2me | solution 1 for Formalism.MainNotions.S.Pv.DegI.memLp_frob_coef
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T08:58:08.291372+00:00
-- url     : https://prove2.me/submissions/280e403b-8907-44b4-b17a-947bef12d3f0

import Definitions.hex_df.hex_74.Def_Formalism_SharpRestriction_CuspSpanNormBounds_HCFiniteKMultiplicityGapped
import Definitions.hex_3f.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SphericalL1StatementOfProjectors
import Definitions.hex_40.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_DecayHypothesisOfLargeConstants
import Definitions.hex_48.hex_86.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_FamilyDegreeRatioOfL2Uniqueness
import Definitions.hex_9e.hex_c6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_MemLpFrobCoef
import Theorems.hex_71.hex_fc.Thm_Formalism_MainNotions_S_Pv_DegI_frob_eq_sqrt_hs
import Theorems.hex_9c.hex_4d.Thm_Formalism_MainNotions_S_Pv_DegI_continuous_frob
import Theorems.hex_b0.hex_24.Thm_Formalism_MainNotions_S_Pv_DegI_lowK_fd
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_e6.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_frob
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_2e.hex_3b.Thm_Formalism_HermitianLattices_CumulantEstimateDefs_CumulantEstimates_inner
import Theorems.hex_68.hex_0b.Thm_Formalism_MainNotions_BridgeCPX_HCAdmDSG_of_mult
import Theorems.hex_99.hex_cc.Thm_Formalism_MainNotions_BridgeCPX_kfin_decay_UJ
import Theorems.hex_10.hex_bf.Thm_Formalism_MainNotions_BridgeDS3_HC_finite_K_multiplicity_gapped
import Theorems.hex_a0.hex_fb.Thm_Formalism_MainNotions_BridgeLemma_L1_card_SgIx_le
import Theorems.hex_8b.hex_7b.Thm_Formalism_MainNotions_BridgeLemma_L1_exists_sign
import Theorems.hex_42.hex_e8.Thm_Formalism_MainNotions_BridgeLemma_L1_integrable_of_decay
import Theorems.hex_01.hex_67.Thm_Formalism_MainNotions_BridgeLemma_LocGen_mul
import Theorems.hex_d7.hex_82.Thm_Formalism_MainNotions_BridgeLemma_LocGen_pow
import Theorems.hex_3b.hex_2f.Thm_Formalism_MainNotions_BridgeLemma_exists_highest_weight_unit
import Theorems.hex_d3.hex_6b.Thm_Formalism_MainNotions_BridgeLemma_one_le_hilbert_schmidt_of_mem
import Theorems.hex_32.hex_f4.Thm_Formalism_MainNotions_BridgeLemma_poly_decay_of_decay_statement
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_6b.hex_05.Thm_Formalism_MainNotions_GapDS_thrDS_le
import Theorems.hex_85.hex_2e.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_InA_mul
import Theorems.hex_10.hex_b6.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_InA_pow
import Theorems.hex_8e.hex_00.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Smooth2_congr
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_59.hex_11.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_mul
import Theorems.hex_32.hex_e8.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_pow
import Theorems.hex_9d.hex_da.Thm_Formalism_REAL_continuous_coeMatrix
import Theorems.hex_e8.hex_47.Thm_Formalism_SL_P_SphereChartDerivatives_sn_cast
import Theorems.hex_90.hex_4e.Thm_Formalism_SL_P_SphereChartDerivatives_sn_last
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.blk_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_val
attribute [local simp] Formalism.FourierDecayAlt.P.A5x5.mv_apply
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Formalism.SL.P.SphereChartDerivatives.sn_cast
attribute [local simp] Formalism.SL.P.SphereChartDerivatives.sn_last
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open MeasureTheory Matrix
open scoped InnerProductSpace
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Pv Formalism.MainNotions.S.Pv.DegI
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.MainNotions.BridgeLemma Formalism.MainNotions.PlaceDegreeData
variable {n : ℕ} {ε : Fin n → Bool} {lam : Fin n → ℝ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]
variable [Fact Formalism.MainNotions.BridgeCPX.HCMultDSG] [Fact Formalism.MainNotions.DiscreteSeriesWeylDimension.LowKMultOneG]
namespace Formalism.MainNotions.S.Pv.DegI
theorem _root_.solution (D0 : Formalism.BasicNotions.D7) (hDec : DiscreteSeriesDecayBound D0) (hlam : IsHCParam lam)
    {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} (hσ : IsDS ε lam σ) {h : ℝ} (hgap : GapAtLeast ε lam h)
    (hh : 200 * (n : ℝ) ^ 3 ≤ h) (hpos : 1 ≤ min (pOf ε) (qOf ε)) {v w : H} (hv : IsKFin ε σ v)
    (hw : IsKFin ε σ w) :
    MemLp (fun g : Formalism.REAL.UJ ε => (frob (umat g) : ℂ) * coefOn σ v w g) 2 (Formalism.REAL.muG ε) := by
  obtain ⟨s, hcs⟩ := L1.exists_sign ε
  set q0 : ℕ := min (pOf ε) (qOf ε) with hq0
  have hqn : q0 ≤ n := hcs ▸ L1.card_SgIx_le ε s
  have hn1 : 1 ≤ n := le_trans hpos hqn
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hqR : (1 : ℝ) ≤ q0 := by exact_mod_cast hpos
  have hqnR : (q0 : ℝ) ≤ n := by exact_mod_cast hqn
  have hn3 : (1 : ℝ) ≤ (n : ℝ) ^ 3 := one_le_pow₀ hnR
  have hh0 : 0 ≤ h := le_trans (by positivity) hh

  have hth : Formalism.MainNotions.GapDS.thrDS ε < h := by
    have := Formalism.MainNotions.GapDS.thrDS_le ε
    linarith
  have h120 : 120 * (n : ℝ) * ((min (pOf ε) (qOf ε) : ℕ) : ℝ) ^ ((3 : ℝ) / 2) ≤ h := by
    rw [← hq0]
    have e1 : (q0 : ℝ) ^ ((3 : ℝ) / 2) ≤ (n : ℝ) ^ (2 : ℕ) := by
      calc (q0 : ℝ) ^ ((3 : ℝ) / 2) ≤ (q0 : ℝ) ^ ((2 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hqR (by norm_num)
        _ = (q0 : ℝ) ^ (2 : ℕ) := by rw [← Real.rpow_natCast]; norm_num
        _ ≤ (n : ℝ) ^ (2 : ℕ) := pow_le_pow_left₀ (by linarith) hqnR 2
    calc 120 * (n : ℝ) * (q0 : ℝ) ^ ((3 : ℝ) / 2) ≤ 120 * (n : ℝ) * (n : ℝ) ^ (2 : ℕ) :=
          mul_le_mul_of_nonneg_left e1 (by positivity)
      _ = 120 * (n : ℝ) ^ 3 := by ring
      _ ≤ h := by linarith

  have := lowK_fd hlam hσ hgap hth
  have hE : IsOrthProjOnto (lowKSub ε lam σ).starProjection (lowKSub ε lam σ) :=
    ⟨(lowKSub ε lam σ).isIdempotentElem_starProjection,
      fun x y => Submodule.inner_starProjection_left_eq_right _ x y, Submodule.range_starProjection _⟩
  obtain ⟨w0, hw0⟩ := exists_highest_weight_unit ε lam σ hσ
  have hlow : IsLowUnit ε lam σ w0 := ⟨hw0.1, hw0.2.1⟩
  have hw00 : w0 ≠ 0 := by
    intro h0
    have := hw0.1
    rw [h0, norm_zero] at this
    norm_num at this

  set A : ℝ := h / (8 * Real.sqrt (2 * (q0 : ℝ))) with hA
  set C0 : ℝ := Real.sqrt n ^ A * Real.exp (A / Real.sqrt (2 * (q0 : ℝ))) with hC0
  have hsq0 : 0 < Real.sqrt (2 * (q0 : ℝ)) := Real.sqrt_pos.2 (by positivity)
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  have hC00 : 0 ≤ C0 := by rw [hC0]; positivity
  have hdec : ∀ g : Formalism.REAL.UJ ε, ‖⟪w0, σ (umat g) w0⟫_ℂ‖ ≤ C0 * Real.sqrt (Formalism.REAL.hs (umat g)) ^ (-A) := by
    intro g
    have := poly_decay_of_decay_statement D0 hDec n ε lam hlam H σ hσ _ hE h hgap h120 hpos w0 hlow (umat g) g.2
    rw [← hq0] at this
    exact this

  have hU := hσ.2.2.1
  have hadm := BridgeCPX.HCAdmDSG_of_mult BridgeDS3.HC_finite_K_multiplicity_gapped n ε lam H σ hlam hσ h hgap hth
  obtain ⟨Cf, hCf⟩ := BridgeCPX.kfin_decay_UJ hU hσ.2.2.2.1 hadm hw00 hA0 hC00 hdec hv hw [] []
    (by simp) (by simp)
  have hbd : ∀ g : Formalism.REAL.UJ ε, ‖coefOn σ v w g‖ ≤ Cf * Real.sqrt (Formalism.REAL.hs (umat g)) ^ (-A) := fun g =>
    hCf (umat g) g.2

  have hA1 : (n : ℝ) * q0 + 2 ≤ A := by
    have hs2 : Real.sqrt (2 * (q0 : ℝ)) ≤ 2 * n := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith
    rw [hA, le_div_iff₀ (by positivity)]
    have e1 : ((n : ℝ) * q0 + 2) * (8 * Real.sqrt (2 * (q0 : ℝ))) ≤ ((n : ℝ) * n + 2) * (8 * (2 * n)) := by
      apply mul_le_mul (by nlinarith) (by linarith) (by positivity) (by positivity)
    have e2 : ((n : ℝ) * n + 2) * (8 * (2 * n)) ≤ 200 * (n : ℝ) ^ 3 := by nlinarith
    linarith
  have hnq : 0 ≤ (n : ℝ) * q0 := by positivity
  have hA1' : 1 ≤ A := by linarith

  set F : Formalism.REAL.UJ ε → ℂ := fun g => (frob (umat g) : ℂ) * coefOn σ v w g with hF
  have hFc : Continuous F := by
    have h1 : Continuous fun g : Formalism.REAL.UJ ε => σ (umat g) v :=
      (hU.2.2 v).comp_continuous (Formalism.REAL.continuous_coeMatrix ε) (fun g => g.2)
    have h2 : Continuous fun g : Formalism.REAL.UJ ε => coefOn σ v w g := continuous_const.inner h1
    exact (Complex.continuous_ofReal.comp (continuous_frob.comp (Formalism.REAL.continuous_coeMatrix ε))).mul h2
  have hs1 : ∀ g : Formalism.REAL.UJ ε, 1 ≤ Formalism.REAL.hs (umat g) := fun g => one_le_hilbert_schmidt_of_mem ε _ g.2 ⟨0, by omega⟩

  have hFb : ∀ g : Formalism.REAL.UJ ε, ‖F g‖ ^ 2 ≤ Cf ^ 2 * Formalism.REAL.hs (umat g) ^ (1 - A) := by
    intro g
    set B : ℝ := Formalism.REAL.hs (umat g) with hB
    have hB1 : 1 ≤ B := hs1 g
    have hB0 : 0 < B := by linarith
    have hsB : 0 < Real.sqrt B := Real.sqrt_pos.2 hB0
    have hc := hbd g
    rw [← hB] at hc
    have hc0 : 0 ≤ ‖coefOn σ v w g‖ := norm_nonneg _
    have hCf0 : 0 ≤ Cf * Real.sqrt B ^ (-A) := le_trans hc0 hc
    have hnF : ‖F g‖ = Real.sqrt B * ‖coefOn σ v w g‖ := by
      simp only [hF, norm_mul, Complex.norm_real, Real.norm_eq_abs, frob_eq_sqrt_hs, ← hB,
        abs_of_nonneg (Real.sqrt_nonneg _)]
    rw [hnF, mul_pow, Real.sq_sqrt hB0.le]
    have e1 : ‖coefOn σ v w g‖ ^ 2 ≤ (Cf * Real.sqrt B ^ (-A)) ^ 2 := pow_le_pow_left₀ hc0 hc 2
    have e2 : (Cf * Real.sqrt B ^ (-A)) ^ 2 = Cf ^ 2 * B ^ (-A) := by
      rw [mul_pow, ← Real.rpow_natCast (Real.sqrt B ^ (-A)), ← Real.rpow_mul hsB.le, Real.sqrt_eq_rpow,
        ← Real.rpow_mul hB0.le]
      congr 2
      push_cast
      ring
    have e3 : B * (Cf ^ 2 * B ^ (-A)) = Cf ^ 2 * B ^ (1 - A) := by
      rw [sub_eq_add_neg, Real.rpow_add hB0, Real.rpow_one]
      ring
    calc B * ‖coefOn σ v w g‖ ^ 2 ≤ B * (Cf ^ 2 * B ^ (-A)) := by
          rw [← e2]; exact mul_le_mul_of_nonneg_left e1 hB0.le
      _ = Cf ^ 2 * B ^ (1 - A) := e3

  set M : ℝ := max (Cf ^ 2) 1 with hM
  have hM1 : 1 ≤ M := le_max_right _ _
  have hM0 : 0 < M := by linarith
  have hCM : Cf ^ 2 ≤ M := le_max_left _ _
  set f : Formalism.REAL.UJ ε → ℂ := fun g => ((‖F g‖ ^ 2 / M : ℝ) : ℂ) with hf
  have hfc : Continuous f := Complex.continuous_ofReal.comp ((hFc.norm.pow 2).div_const M)
  have hfle : ∀ g, ‖F g‖ ^ 2 / M ≤ Formalism.REAL.hs (umat g) ^ (1 - A) := by
    intro g
    rw [div_le_iff₀ hM0]
    have hp : 0 ≤ Formalism.REAL.hs (umat g) ^ (1 - A) := Real.rpow_nonneg (by linarith [hs1 g]) _
    calc ‖F g‖ ^ 2 ≤ Cf ^ 2 * Formalism.REAL.hs (umat g) ^ (1 - A) := hFb g
      _ ≤ M * Formalism.REAL.hs (umat g) ^ (1 - A) := mul_le_mul_of_nonneg_right hCM hp
      _ = Formalism.REAL.hs (umat g) ^ (1 - A) * M := by ring
  have hfn : ∀ g, ‖f g‖ = ‖F g‖ ^ 2 / M := by
    intro g
    simp only [hf, Complex.norm_real, Real.norm_eq_abs]
    exact abs_of_nonneg (by positivity)
  have hone : ∀ g, ‖f g‖ ≤ 1 := by
    intro g
    rw [hfn]
    exact (hfle g).trans (Real.rpow_le_one_of_one_le_of_nonpos (hs1 g) (by linarith))
  have hint : Integrable f (Formalism.REAL.muG ε) := by
    refine L1.integrable_of_decay ε s f hfc hone (2 * (A - 1)) ?_ (fun g hg => ?_)
    · rw [hcs]
      push_cast
      linarith
    · have hG0 : 0 < Formalism.REAL.hsG g := lt_trans (by positivity) hg
      have hn0 : (0 : ℝ) < n := by linarith
      have hx0 : 0 < Formalism.REAL.hsG g / n := div_pos hG0 hn0
      refine ⟨Real.log (Formalism.REAL.hsG g / n) / 2, ?_, ?_⟩
      · rw [show 2 * (Real.log (Formalism.REAL.hsG g / n) / 2) = Real.log (Formalism.REAL.hsG g / n) by ring,
          Real.exp_log hx0]
        rw [mul_div_cancel₀ _ hn0.ne']
      · have hgeq : Formalism.REAL.hsG g = Formalism.REAL.hs (umat g) := rfl
        rw [hfn]
        refine (hfle g).trans ?_
        set t : ℝ := Real.log (Formalism.REAL.hsG g / n) / 2 with ht
        have e2 : (n : ℝ) ^ (1 - A) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hnR (by linarith)
        have e3 : (Formalism.REAL.hsG g / n) ^ (1 - A) = Real.exp (-(2 * (A - 1) * t)) := by
          rw [Real.rpow_def_of_pos hx0, ht]
          congr 1
          ring
        have e0 : Formalism.REAL.hs (umat g) = n * (Formalism.REAL.hsG g / n) := by
          rw [← hgeq]; field_simp
        calc Formalism.REAL.hs (umat g) ^ (1 - A) = (n * (Formalism.REAL.hsG g / n)) ^ (1 - A) := by rw [e0]
          _ = (n : ℝ) ^ (1 - A) * (Formalism.REAL.hsG g / n) ^ (1 - A) := Real.mul_rpow hn0.le hx0.le
          _ ≤ 1 * (Formalism.REAL.hsG g / n) ^ (1 - A) :=
              mul_le_mul_of_nonneg_right e2 (Real.rpow_nonneg hx0.le _)
          _ = Real.exp (-(2 * (A - 1) * t)) := by rw [one_mul, e3]
  have hsq : Integrable (fun g => ‖F g‖ ^ 2) (Formalism.REAL.muG ε) := by
    have h1 := (hint.re).const_mul M
    refine h1.congr (Filter.Eventually.of_forall fun g => ?_)
    have e : (f g).re = ‖F g‖ ^ 2 / M := by rw [hf]; exact Complex.ofReal_re _
    show M * (f g).re = ‖F g‖ ^ 2
    rw [e]
    field_simp
  exact (memLp_two_iff_integrable_sq_norm hFc.aestronglyMeasurable).2 hsq
end Formalism.MainNotions.S.Pv.DegI
