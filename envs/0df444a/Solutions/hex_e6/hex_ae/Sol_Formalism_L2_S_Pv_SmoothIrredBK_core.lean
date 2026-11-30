-- Prove2me | solution 1 for Formalism.L2.S.Pv.SmoothIrredBK.core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:56:42.507567+00:00
-- url     : https://prove2.me/submissions/f12cad4c-913b-4506-882d-133dc556cabe

import Definitions.hex_52.hex_1e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_BesselSplit
import Definitions.hex_4a.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselNeZeroOfCyclicOrbit
import Definitions.hex_f9.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LowestKTypeMultiplicity
import Definitions.hex_0e.hex_07.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_DifferentialAction_DifferentialActionLemma_DsigWSmul
import Definitions.hex_34.hex_f0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHGlue
import Definitions.hex_a9.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialGaugeOfGaugeIdentitySlices
import Definitions.hex_27.hex_55.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_SmoothIrredBK
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_89.hex_15.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_sum
import Theorems.hex_ac.hex_cd.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_sum
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_7b.hex_0a.Thm_Formalism_FourierDecayAlt_P_WirtingerIntegrationByParts_Bd_sum
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_b1.hex_dd.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_urep_of_DS
import Theorems.hex_7b.hex_62.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_sum
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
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
import Theorems.hex_3a.hex_d9.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_DifferentialActionLinearity_CW_dsigW_add
import Theorems.hex_bc.hex_02.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_DifferentialActionLinearity_CW_dsigW_smul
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
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_first_eq_one
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_last_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_first_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_last
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_F
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_L
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_res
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
open MeasureTheory
open scoped InnerProductSpace
noncomputable section
open Formalism Formalism.L2 Formalism.L2.S Formalism.L2.S.Pv Formalism.L2.S.Pv.SmoothIrredBK
open Formalism.QuantumDeterminants Formalism.MainNotions.S
variable {k r : ℕ} {ε : Fin (2 * r + k + 1) → Bool} {lam : Fin (2 * r + k + 1) → ℝ}
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {σ : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ → (H →L[ℂ] H)}
namespace Formalism.L2.S.Pv.SmoothIrredBK
theorem _root_.solution (hσ : IsDSHpk k r ε lam σ) {μG : Measure (Mt k r)} (hG : IsHaarOn (UH (Hpk k r)) μG)
    {w : H} (hw : w ∈ smoothVecs (k := k) (r := r) σ) (m : H → ℂ)
    (hadd : ∀ v ∈ smoothVecs (k := k) (r := r) σ, ∀ v' ∈ smoothVecs (k := k) (r := r) σ, m (v + v') = m v + m v')
    (hsm : ∀ (a : ℂ), ∀ v ∈ smoothVecs (k := k) (r := r) σ, m (a • v) = a • m v)
    (C : ℝ) (Ws : List (List (Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ)))
    (hWs : ∀ W ∈ Ws, ∀ X ∈ W, InLieHpk k r X)
    (hbd : ∀ v ∈ smoothVecs (k := k) (r := r) σ, ‖m v‖ ≤ C * (Ws.map fun W => ‖dsigW (k := k) (r := r) σ W v‖).sum)
    (hz : ∀ x ∈ UH (Hpk k r), m (σ x w) = 0) {u : H} (hu : u ∈ smoothVecs (k := k) (r := r) σ) (f : Mt k r → ℂ)
    (hf : ∀ W : List (Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ), (∀ X ∈ W, InLieHpk k r X) →
      Integrable (fun x => f x • dsigW (k := k) (r := r) σ W (σ (Matrix.of x) w)) μG ∧
      dsigW (k := k) (r := r) σ W u = ∫ x, f x • dsigW (k := k) (r := r) σ W (σ (Matrix.of x) w) ∂μG) :
    m u = 0 := by
  have hU : IsURepOn (UH (Hpk k r)) σ := Formalism.MainNotions.LowestKTypeMultiplicity.urep_of_DS hσ
  set n := Ws.length with hn
  have hWi : ∀ i : Fin n, ∀ Y ∈ Ws.get i, InLieHpk k r Y := fun i => hWs _ (List.get_mem _ _)
  let ι : H → (Fin n → H) := fun v i => dsigW (k := k) (r := r) σ (Ws.get i) v
  let T : smoothSub (k := k) (r := r) σ →ₗ[ℂ] (Fin n → H) :=
    { toFun := fun s => ι s
      map_add' := fun a b => funext fun i => ReciprocityTheory.ChartRestriction.DS.Lap.DifferentialActionLinearity.CW.dsigW_add hU a.2 b.2 _ (hWi i)
      map_smul' := fun c a => funext fun i => ReciprocityTheory.ChartRestriction.DS.Lap.DifferentialActionLinearity.CW.dsigW_smul hU c a.2 _ (hWi i) }
  let M : smoothSub (k := k) (r := r) σ →ₗ[ℂ] ℂ :=
    { toFun := fun s => m s
      map_add' := fun a b => hadd _ a.2 _ b.2
      map_smul' := fun c a => hsm c _ a.2 }
  have hsum : ∀ v : H, (Ws.map fun W => ‖dsigW (k := k) (r := r) σ W v‖).sum ≤ n * ‖ι v‖ := by
    intro v
    have h1 : ∀ x ∈ Ws.map (fun W => ‖dsigW (k := k) (r := r) σ W v‖), x ≤ ‖ι v‖ := by
      intro x hx
      obtain ⟨W, hW, rfl⟩ := List.mem_map.1 hx
      obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hW
      exact norm_le_pi_norm (ι v) i
    have := List.sum_le_card_nsmul _ _ h1
    rw [List.length_map, nsmul_eq_mul] at this
    exact this
  have hker : LinearMap.ker T ≤ LinearMap.ker M := by
    intro s hs
    rw [LinearMap.mem_ker] at hs ⊢
    have h0 : ι s = 0 := hs
    have hb := hbd s s.2
    have hz0 : (Ws.map fun W => ‖dsigW (k := k) (r := r) σ W (s : H)‖).sum = 0 := by
      refine le_antisymm ?_ (List.sum_nonneg fun x hx => by
        obtain ⟨W, -, rfl⟩ := List.mem_map.1 hx; exact norm_nonneg _)
      have := hsum s
      rw [h0, norm_zero, mul_zero] at this
      exact this
    rw [hz0, mul_zero] at hb
    exact norm_le_zero_iff.1 hb
  let g : LinearMap.range T →ₗ[ℂ] ℂ := (LinearMap.ker T).liftQ M hker ∘ₗ T.quotKerEquivRange.symm.toLinearMap
  have hg : ∀ s : smoothSub (k := k) (r := r) σ, g ⟨T s, LinearMap.mem_range_self T s⟩ = m s := by
    intro s
    show (LinearMap.ker T).liftQ M hker (T.quotKerEquivRange.symm ⟨T s, _⟩) = m s
    rw [LinearMap.quotKerEquivRange_symm_apply_image, Submodule.mkQ_apply, Submodule.liftQ_apply]
    rfl
  have hbound : ∀ p : LinearMap.range T, ‖g p‖ ≤ (|C| * n) * ‖p‖ := by
    rintro ⟨p, s, rfl⟩
    rw [hg s]
    have hb := hbd s s.2
    have h2 := hsum s
    have hS0 : 0 ≤ (Ws.map fun W => ‖dsigW (k := k) (r := r) σ W (s : H)‖).sum :=
      List.sum_nonneg fun x hx => by obtain ⟨W, -, rfl⟩ := List.mem_map.1 hx; exact norm_nonneg _
    have hp : ‖(⟨T s, LinearMap.mem_range_self T s⟩ : LinearMap.range T)‖ = ‖ι s‖ := rfl
    rw [hp]
    calc ‖m s‖ ≤ C * (Ws.map fun W => ‖dsigW (k := k) (r := r) σ W (s : H)‖).sum := hb
      _ ≤ |C| * (Ws.map fun W => ‖dsigW (k := k) (r := r) σ W (s : H)‖).sum :=
          mul_le_mul_of_nonneg_right (le_abs_self C) hS0
      _ ≤ |C| * (n * ‖ι s‖) := mul_le_mul_of_nonneg_left h2 (abs_nonneg C)
      _ = |C| * n * ‖ι s‖ := by ring
  let g' : LinearMap.range T →L[ℂ] ℂ := g.mkContinuous (|C| * n) hbound
  obtain ⟨Λ, hΛ, -⟩ := exists_extension_norm_eq (LinearMap.range T) g'

  have key1 : m u = Λ (ι u) := by
    have h1 := hΛ ⟨T ⟨u, hu⟩, LinearMap.mem_range_self T _⟩
    have h2 : ((⟨T ⟨u, hu⟩, LinearMap.mem_range_self T _⟩ : LinearMap.range T) : Fin n → H) = ι u := rfl
    rw [h2] at h1
    rw [h1]
    exact (hg ⟨u, hu⟩).symm

  have hFint : Integrable (fun x => f x • ι (σ (Matrix.of x) w)) μG := by
    refine integrable_pi_iff.2 fun i => ?_
    exact (hf (Ws.get i) (hWi i)).1
  have key2 : ι u = ∫ x, f x • ι (σ (Matrix.of x) w) ∂μG := by
    funext i
    have e := ContinuousLinearMap.integral_comp_comm (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => H) i) hFint
    simp only [ContinuousLinearMap.proj_apply] at e
    rw [← e]
    exact (hf (Ws.get i) (hWi i)).2
  rw [key1, key2, ← ContinuousLinearMap.integral_comp_comm Λ hFint]
  have hae : ∀ᵐ x ∂μG, Matrix.of x ∈ UH (Hpk k r) := by rw [ae_iff]; simpa using hG.2.2.1
  refine (integral_congr_ae (g := fun _ => (0 : ℂ)) ?_).trans (by simp)
  filter_upwards [hae] with x hx
  have hsx : σ (Matrix.of x) w ∈ smoothVecs (k := k) (r := r) σ := Formalism.MainNotions.LowestKTypeMultiplicity.smooth_orbit hU hw hx
  rw [map_smul]
  have h1 := hΛ ⟨T ⟨_, hsx⟩, LinearMap.mem_range_self T _⟩
  have h2 : ((⟨T ⟨_, hsx⟩, LinearMap.mem_range_self T _⟩ : LinearMap.range T) : Fin n → H) = ι (σ (Matrix.of x) w) := rfl
  rw [h2] at h1
  show f x • Λ (ι (σ (Matrix.of x) w)) = (0 : ℂ)
  have e3 : Λ (ι (σ (Matrix.of x) w)) = m (σ (Matrix.of x) w) := by
    rw [h1]
    exact hg ⟨_, hsx⟩
  rw [e3, hz _ hx, smul_zero]
end Formalism.L2.S.Pv.SmoothIrredBK
