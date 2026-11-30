-- Prove2me | solution 1 for Formalism.MainNotions.KappaEndpoints.pairs_of_corank_pairs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T23:21:36.024956+00:00
-- url     : https://prove2.me/submissions/ead7b9dc-e295-4b53-8728-6d7bbe76e33c

import Definitions.hex_eb.hex_0a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_IdentityCellAdmissibleOfNormalisation
import Definitions.hex_2d.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeIndexAndWeightTheory
import Definitions.hex_52.hex_68.Def_Formalism_FlagUnipotentLattices_AutBoundOfMinkowskiBound
import Definitions.hex_a3.hex_a0.Def_Formalism_FlagUnipotentLattices_LiftFixesBaseVector
import Definitions.hex_0c.hex_ee.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_ParabolicSumAdmissibleOfParabolic
import Definitions.hex_78.hex_0a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NormAdditiveCharacterTypePrimeEqOne
import Definitions.hex_ff.hex_4d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonGenericAndKTwoTheorems
import Definitions.hex_40.hex_20.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilySeparationBound
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_93.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_MassAndBranchingHypotheses
import Definitions.hex_ec.hex_b6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThresholdCubicInequalitySignPattern
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_b9.hex_af.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_HypothesesNumericalConsequences
import Definitions.hex_4b.hex_9a.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_Minkowski
import Definitions.hex_8b.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyPacketOfEquivalentStatement
import Definitions.hex_08.hex_8d.Def_Formalism_FlagUnipotentLattices_IdealCountLeWAsm
import Definitions.hex_51.hex_51.Def_Formalism_FlagUnipotentLattices_IotaCountFullAsm
import Definitions.hex_61.hex_85.Def_Formalism_FlagUnipotentLattices_ValuationProductBound
import Definitions.hex_b0.hex_9b.Def_Formalism_FlagUnipotentLattices_GramSubmersionSplit
import Definitions.hex_80.hex_96.Def_Formalism_SharpRestriction_CuspSpanNormBounds_KappaEndpoints
import Theorems.hex_8f.hex_f2.Thm_Formalism_MainNotions_KappaEndpoints_two_le_scale_b
import Theorems.hex_95.hex_fd.Thm_Formalism_MainNotions_KappaEndpoints_two_rank_add_two_eq_m
import Theorems.hex_f5.hex_65.Thm_Formalism_MainNotions_KappaEndpoints_one_le_degree_f
import Theorems.hex_23.hex_fb.Thm_Formalism_MainNotions_KappaEndpoints_sum_over_coranks_real
import Theorems.hex_34.hex_ef.Thm_Formalism_MainNotions_KappaEndpoints_one_le_sigma_product
import Theorems.hex_56.hex_57.Thm_Formalism_MainNotions_KappaEndpoints_minor_norm_nonneg
import Theorems.hex_88.hex_59.Thm_Formalism_MainNotions_KappaEndpoints_amplitude_exponent_nonneg
import Theorems.hex_1b.hex_9c.Thm_Formalism_MainNotions_KappaEndpoints_minor_norm_le_height
import Theorems.hex_91.hex_fa.Thm_Formalism_MainNotions_KappaEndpoints_sum_corank_terms_le
import Theorems.hex_e7.hex_56.Thm_Formalism_MainNotions_KappaEndpoints_exponent_weight_absorb
import Theorems.hex_4e.hex_93.Thm_Formalism_MainNotions_KappaEndpoints_height_bound_le_nat_pow
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_e8.hex_47.Thm_Formalism_SL_P_SphereChartDerivatives_sn_cast
import Theorems.hex_90.hex_4e.Thm_Formalism_SL_P_SphereChartDerivatives_sn_last
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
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
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.KappaEndpoints
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.MainNotions.BridgeLemma
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (large₂ : SizeData₂ D) (X : TermTie D)
open Classical
namespace Formalism.MainNotions.KappaEndpoints
theorem _root_.solution {C' Cl Cg cb Cu cT CT C0 : ℝ} (hH : NonGenericAndKTwoTheorems.KTwoHypotheses D large₂ C' Cl Cg cb Cu cT CT C0)
    {om : ∀ u : D.what₂.Word, D.s.Term u u → ℝ} {CH Cs C Ch Cp M : ℝ} (Cn N : ℕ) (hCh : 0 ≤ Ch) (hM : 0 ≤ M)
    (hN3 : 3 * Cn ≤ N) (hN : 11 ≤ N) (hCN : C ≤ N) (hCT : CT ≤ N) (hk : k2R0 N * D.R.m ^ 2 ≤ D.R.k) {u : D.what₂.Word}
    (h2 : LatticeIndexAndWeightTheory.T2 D large₂ X om CH Cs C) (hT : LatticeIndexAndWeightTheory.TieOK X u) (hS : PairsOfCorank large₂ X om u M CH Ch Cp C Cn) :
    LabelledPairBound large₂ X om u M CH (Ch + 1) (Cp + 2 * Cn + 10) := by
  intro j' hj' j'' hj'' δ' δ'' S hSm
  have hCh1 : 0 ≤ Ch + 1 := by linarith
  rcases S.eq_empty_or_nonempty with rfl | ⟨p0, hp0⟩
  · simp only [Finset.sum_empty]
    exact mul_nonneg hM (mul_nonneg (amplitude_exponent_nonneg large₂ hCh1 _ _) (amplitude_exponent_nonneg large₂ hCh1 _ _))
  obtain ⟨⟨G1, G2, e1, e2⟩, l1, l2⟩ := hSm p0 hp0
  have hr : 1 ≤ D.R.rS := le_trans (Finset.mem_Icc.1 hj').1 (Finset.mem_Icc.1 hj').2
  set S' := k2S D (large₂.sc.b ^ (CH * (D.R.m : ℝ))) j' δ' with hS'
  set S'' := k2S D (large₂.sc.b ^ (CH * (D.R.m : ℝ))) j'' δ'' with hS''
  set Hn := large₂.sc.b ^ (N * (2 * D.R.rS + 2) ^ 2 * D.R.f) with hHn
  have hS'1 : 1 ≤ S' := one_le_sigma_product _ _ _
  have hS''1 : 1 ≤ S'' := one_le_sigma_product _ _ _
  have hHbn := height_bound_le_nat_pow large₂ (D := D) N hCN
  have hD' : k2Del D j' δ' ≤ Hn * S' ^ 2 := by
    have h := minor_norm_le_height large₂ X h2 hT _ G1
    rw [e1, l1] at h
    exact le_trans h (mul_le_mul_of_nonneg_right hHbn (by positivity))
  have hD'' : k2Del D j'' δ'' ≤ Hn * S'' ^ 2 := by
    have h := minor_norm_le_height large₂ X h2 hT _ G2
    rw [e2, l2] at h
    exact le_trans h (mul_le_mul_of_nonneg_right hHbn (by positivity))
  have hb := two_le_scale_b D large₂
  have hk5 : (5 : ℝ) ≤ D.R.k := by
    have := D.R.m_add_three_le_k; have := D.R.two_le_m
    exact_mod_cast (by omega : 5 ≤ D.R.k)
  have hkb1 : (1 : ℝ) ≤ ((D.R.k : ℝ) * large₂.sc.b) ^ 8 := one_le_pow₀ (by nlinarith)
  have hg : ((D.R.k : ℝ) * large₂.sc.b) ^ 8 ≤ (gS D : ℝ) := by
    unfold gS
    push_cast
    have g0 := (hH.2.2.1 0).1
    have g1 := (hH.2.2.1 1).1
    nlinarith
  have hg0 : (0 : ℝ) < (gS D : ℝ) := by linarith
  have hNT0 : 0 ≤ NT D u := by unfold NT; positivity
  have hNT : NT D u ≤ Hn := by
    have hTu := (hH.2.2.2.2.2.2.1 u).1
    unfold NT
    calc ((D.mem u).A.T : ℝ) ^ D.R.f ≤ (large₂.sc.b ^ (CT * (D.R.m : ℝ))) ^ D.R.f := pow_le_pow_left₀ (Nat.cast_nonneg _) hTu _
      _ = large₂.sc.b ^ (CT * (D.R.m : ℝ) * D.R.f) := by
          rw [← Real.rpow_natCast (large₂.sc.b ^ (CT * (D.R.m : ℝ))) D.R.f, ← Real.rpow_mul (by linarith)]
      _ ≤ Hn := by
          rw [hHn, two_rank_add_two_eq_m D, ← Real.rpow_natCast large₂.sc.b (N * D.R.m ^ 2 * D.R.f)]
          refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
          push_cast
          have hmR : (2 : ℝ) ≤ D.R.m := by exact_mod_cast D.R.two_le_m
          have hf0 : (0 : ℝ) ≤ D.R.f := Nat.cast_nonneg _
          have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
          have a1 : CT * (D.R.m : ℝ) ≤ N * (D.R.m : ℝ) ^ 2 := by
            have : CT * (D.R.m : ℝ) ≤ N * (D.R.m : ℝ) := mul_le_mul_of_nonneg_right hCT (by linarith)
            have : (N : ℝ) * (D.R.m : ℝ) ≤ N * (D.R.m : ℝ) ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) hN0
            linarith
          exact mul_le_mul_of_nonneg_right a1 hf0
  have hreal := sum_over_coranks_real N Cn D.R.k D.R.rS D.R.f large₂.sc.b (gS D : ℝ) (NT D u) (k2Del D j' δ') (k2Del D j'' δ'') S' S''
    hN3 hN hb (one_le_degree_f D) hH.2.2.2.2.2.1 (by rw [two_rank_add_two_eq_m D]; exact hk) hg0 hg hS'1 hS''1 (minor_norm_nonneg _ _) (minor_norm_nonneg _ _)
    hNT0 hD' hD'' hNT
  have hFm0 : ∀ s, 0 ≤ k2Fm u Cn (k2Del D j' δ') (k2Del D j'' δ'') s := by
    intro s
    unfold k2Fm
    have := minor_norm_nonneg (D := D) j' δ'
    have := minor_norm_nonneg (D := D) j'' δ''
    positivity
  have hHb0 : 0 ≤ Hb large₂.sc.b C D.R.m D.R.f := by unfold Hb; exact Real.rpow_nonneg (by linarith) _
  have hFk0 : 0 ≤ k2Fk u (Hb large₂.sc.b C D.R.m D.R.f) (S' * S'') := by unfold k2Fk; positivity
  have hFk : k2Fk u (Hb large₂.sc.b C D.R.m D.R.f) (S' * S'') ≤ k2Fk u Hn (S' * S'') := by
    unfold k2Fk
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hHb0 hHbn _) (by positivity)
  set E0 := k2e large₂ CH Ch Cp j' δ' * k2e large₂ CH Ch Cp j'' δ'' with hE0
  have hE00 : 0 ≤ E0 := mul_nonneg (amplitude_exponent_nonneg large₂ hCh _ _) (amplitude_exponent_nonneg large₂ hCh _ _)
  have hmaps : ∀ p ∈ S, k2s X p ∈ S.image (k2s X) := fun p hp => Finset.mem_image_of_mem _ hp
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  calc ∑ s ∈ S.image (k2s X), ∑ p ∈ S with k2s X p = s, X.wRow p * (om u (D.s.pfst p) * om u (D.s.psnd p))
      ≤ ∑ s ∈ S.image (k2s X), M * E0 * k2F u Cn (k2Del D j' δ') (k2Del D j'' δ'') (Hb large₂.sc.b C D.R.m D.R.f) (S' * S'') s := by
        refine Finset.sum_le_sum fun s _ => ?_
        exact hS j' hj' j'' hj'' δ' δ'' s _ (fun p hp => by
          obtain ⟨m1, m2⟩ := Finset.mem_filter.1 hp
          exact ⟨(hSm p m1).1, (hSm p m1).2.1, (hSm p m1).2.2, m2⟩)
    _ = M * E0 * ∑ s ∈ S.image (k2s X), k2F u Cn (k2Del D j' δ') (k2Del D j'' δ'') (Hb large₂.sc.b C D.R.m D.R.f) (S' * S'') s := by
        rw [Finset.mul_sum]
    _ ≤ M * E0 * (3 * (S' * S'') ^ ((2 * Cn + 10) * D.R.k)) := by
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hM hE00)
        refine le_trans (sum_corank_terms_le u Cn _ _ _ _ hFm0 hFk0 _) ?_
        refine le_trans ?_ hreal
        have : k2Fk u Hn (S' * S'') = (2 / (gS D : ℝ)) ^ (D.R.k * D.R.k * D.R.f) * ((4 * D.R.k * D.R.f : ℕ) : ℝ) ^ (4 * D.R.k * D.R.f) *
            NT D u ^ D.R.k * (Hn ^ (10 * D.R.k) * (S' * S'') ^ (10 * D.R.k)) := rfl
        rw [← this]
        have hmid : ∑ s ∈ Finset.Icc 1 (D.R.k - 1), k2Fm u Cn (k2Del D j' δ') (k2Del D j'' δ'') s =
            ∑ s ∈ Finset.Icc 1 (D.R.k - 1), ((Cn : ℝ) / (gS D : ℝ)) ^ (s * D.R.k * D.R.f) *
              (k2Del D j' δ' * k2Del D j'' δ'' * NT D u) ^ (Cn * s) * ((Cn * s * D.R.f : ℕ) : ℝ) ^ (4 * s * D.R.f) := rfl
        rw [← hmid]
        linarith
    _ ≤ M * (k2e large₂ CH (Ch + 1) (Cp + 2 * Cn + 10) j' δ' * k2e large₂ CH (Ch + 1) (Cp + 2 * Cn + 10) j'' δ'') := by
        have s1 := exponent_weight_absorb large₂ (CH := CH) (Cp := Cp) hCh hr Cn j' δ'
        have s2 := exponent_weight_absorb large₂ (CH := CH) (Cp := Cp) hCh hr Cn j'' δ''
        rw [← hS'] at s1
        rw [← hS''] at s2
        have n1 : 0 ≤ 2 * k2e large₂ CH Ch Cp j' δ' * S' ^ ((2 * Cn + 10) * D.R.k) :=
          mul_nonneg (mul_nonneg zero_le_two (amplitude_exponent_nonneg large₂ hCh _ _)) (by positivity)
        have n2 : 0 ≤ 2 * k2e large₂ CH Ch Cp j'' δ'' * S'' ^ ((2 * Cn + 10) * D.R.k) :=
          mul_nonneg (mul_nonneg zero_le_two (amplitude_exponent_nonneg large₂ hCh _ _)) (by positivity)
        have s3 := mul_le_mul s1 s2 n2 (amplitude_exponent_nonneg large₂ hCh1 _ _)
        have hpos : 0 ≤ E0 * (S' * S'') ^ ((2 * Cn + 10) * D.R.k) := mul_nonneg hE00 (by positivity)
        have s4 : E0 * (3 * (S' * S'') ^ ((2 * Cn + 10) * D.R.k)) ≤
            (2 * k2e large₂ CH Ch Cp j' δ' * S' ^ ((2 * Cn + 10) * D.R.k)) * (2 * k2e large₂ CH Ch Cp j'' δ'' * S'' ^ ((2 * Cn + 10) * D.R.k)) := by
          have : (2 * k2e large₂ CH Ch Cp j' δ' * S' ^ ((2 * Cn + 10) * D.R.k)) * (2 * k2e large₂ CH Ch Cp j'' δ'' * S'' ^ ((2 * Cn + 10) * D.R.k)) =
              4 * (E0 * (S' * S'') ^ ((2 * Cn + 10) * D.R.k)) := by rw [hE0, mul_pow]; ring
          rw [this]; linarith
        calc M * E0 * (3 * (S' * S'') ^ ((2 * Cn + 10) * D.R.k)) = M * (E0 * (3 * (S' * S'') ^ ((2 * Cn + 10) * D.R.k))) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (le_trans s4 s3) hM
end Formalism.MainNotions.KappaEndpoints
