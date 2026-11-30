-- Prove2me | solution 1 for WlocSk.HM.prod_haar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T18:19:29.843415+00:00
-- url     : https://prove2.me/submissions/8b32a5db-882d-4c2f-8040-624d3614cf24

import Definitions.hex_09.hex_fd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_HaarWN
import Definitions.hex_76.hex_f5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_SubgroupHypothesisHolds
import Definitions.hex_9b.hex_70.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_ProductDecompositionHolds
import Theorems.hex_0a.hex_d8.Thm_WlocSk_HM_jinv_mul
import Theorems.hex_14.hex_34.Thm_WlocSk_HM_mul_jinv
import Theorems.hex_d3.hex_c0.Thm_WlocSk_HM_jinv_eq
import Theorems.hex_29.hex_ed.Thm_WlocSk_HM_jinv_cont
import Theorems.hex_65.hex_eb.Thm_WlocSk_HM_lmul_meas
import Theorems.hex_19.hex_99.Thm_WlocSk_HM_mulP_meas
import Theorems.hex_d9.hex_17.Thm_WlocSk_HM_s_clsub
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_36.hex_d9.Thm_Formalism_FourierDecayAlt_P_B2x3_compactW
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_c9.hex_3b.Thm_Formalism_MainNotions_BridgeLemma_IsOrthogonalProjection_compl
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_61.hex_46.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_prod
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
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_2f.hex_a6.Thm_Reformulated_AutPerF_Bcris_map_congr
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_ca.hex_5f.Thm_Reformulated_AutPerF_Bst_map_congr
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
import Theorems.hex_92.hex_39.Thm_WlocSk_HM_compactW
import Theorems.hex_34.hex_c8.Thm_WlocSk_HM_sigma_of_compact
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
open MeasureTheory Matrix Topology
open scoped ENNReal NNReal Pointwise
open WlocSk WlocSk.HM
open Formalism.QuantumDeterminants Formalism.MainNotions.S
variable {k r : ℕ}
namespace WlocSk.HM
theorem _root_.solution (z : Fin (2 * r + k + 1) → ℂ) (hz : inWb k r z) (hT : 0 < Tz k r z)
    (hconj : ∀ h ∈ UWset k r z, ∀ m ∈ Nset k r, h⁻¹ * m * h ∈ Nset k r)
    (μW μN : Measure (Mt k r)) (hW : IsHaarOn (UWset k r z) μW) (hN : IsHaarOn (Nset k r) μN)
    [IsFiniteMeasure μW] (hNc : ∀ K : Set (Mt k r), IsCompact K → μN K < ⊤) :
    IsHaarOn (Sset k r z) ((μW.prod μN).map mulP) := by
  obtain ⟨hσW, hW0, hWc, hWl⟩ := hW
  obtain ⟨hσN, hN0, hNcc, hNl⟩ := hN
  have hSc := s_clsub z hz hT hconj
  have hm := mulP_meas (k := k) (r := r)
  have aeW : ∀ᵐ p ∂(μW.prod μN), (Matrix.of p.1 : Mx k r) ∈ UWset k r z := by
    rw [ae_iff]
    have : {p : Mt k r × Mt k r | ¬ (Matrix.of p.1 : Mx k r) ∈ UWset k r z} =
        {x : Mt k r | Matrix.of x ∉ UWset k r z} ×ˢ Set.univ := by
      ext p; exact ⟨fun h => ⟨h, trivial⟩, fun h => h.1⟩
    rw [this, Measure.prod_prod, hWc, zero_mul]
  have aeN : ∀ᵐ p ∂(μW.prod μN), (Matrix.of p.2 : Mx k r) ∈ Nset k r := by
    rw [ae_iff]
    have : {p : Mt k r × Mt k r | ¬ (Matrix.of p.2 : Mx k r) ∈ Nset k r} =
        Set.univ ×ˢ {x : Mt k r | Matrix.of x ∉ Nset k r} := by
      ext p; exact ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
    rw [this, Measure.prod_prod, hNcc, mul_zero]

  have hUWc : @IsCompact (Mt k r) _ (UWset k r z) := compactW z hz hT
  have hfc : ∀ K : Set (Mt k r), IsCompact K → ((μW.prod μN).map mulP) K < ⊤ := by
    intro K hK
    let f : Mt k r × Mt k r → Mt k r := fun q => (jinv (Matrix.of q.1) * Matrix.of q.2 : Mx k r)
    have hf : Continuous f := (jinv_cont.comp continuous_fst).matrix_mul continuous_snd
    have hK' : IsCompact (f '' ((UWset k r z : Set (Mt k r)) ×ˢ K)) := (hUWc.prod hK).image hf
    have hsub : (mulP ⁻¹' K : Set (Mt k r × Mt k r)) ≤ᵐ[μW.prod μN]
        (Set.univ ×ˢ (f '' ((UWset k r z : Set (Mt k r)) ×ˢ K))) := by
      filter_upwards [aeW] with p h1 hp
      refine ⟨trivial, ⟨(p.1, mulP p), ⟨h1, hp⟩, ?_⟩⟩
      show jinv (Matrix.of p.1) * (Matrix.of p.1 * Matrix.of p.2) = Matrix.of p.2
      rw [← Matrix.mul_assoc, jinv_mul h1.1, Matrix.one_mul]
    rw [Measure.map_apply hm hK.isClosed.measurableSet]
    refine lt_of_le_of_lt (measure_mono_ae hsub) ?_
    rw [Measure.prod_prod]
    exact ENNReal.mul_lt_top (measure_lt_top μW _) (hNc _ hK')

  have hρ0 : (μW.prod μN).map mulP ≠ 0 := by
    intro h0
    have h1 := congrArg (fun ν : Measure (Mt k r) => ν Set.univ) h0
    simp only [Measure.map_apply hm MeasurableSet.univ, Measure.coe_zero, Pi.zero_apply] at h1
    rw [Set.preimage_univ, ← Set.univ_prod_univ, Measure.prod_prod, mul_eq_zero] at h1
    rcases h1 with h | h
    · exact hW0 (Measure.measure_univ_eq_zero.mp h)
    · exact hN0 (Measure.measure_univ_eq_zero.mp h)

  have hSm : MeasurableSet {x : Mt k r | Matrix.of x ∉ Sset k r z} :=
    (show @IsClosed (Mt k r) _ (Sset k r z) from hSc.closed).measurableSet.compl
  have hconc : ((μW.prod μN).map mulP) {x : Mt k r | Matrix.of x ∉ Sset k r z} = 0 := by
    rw [Measure.map_apply hm hSm]
    have hae : ∀ᵐ p ∂(μW.prod μN), ¬ (p ∈ mulP ⁻¹' {x : Mt k r | Matrix.of x ∉ Sset k r z}) := by
      filter_upwards [aeW, aeN] with p h1 h2
      intro hp
      exact hp ⟨Matrix.of p.1, h1, Matrix.of p.2, h2, rfl⟩
    exact measure_mono_null (fun p hp => not_not_intro hp) (ae_iff.mp hae)

  have leftW : ∀ h₀ ∈ UWset k r z, ((μW.prod μN).map mulP).map (lmulM h₀) = (μW.prod μN).map mulP := by
    intro h₀ hh₀
    rw [Measure.map_map (lmul_meas h₀) hm]
    have e : (lmulM h₀ ∘ mulP : Mt k r × Mt k r → Mt k r) = mulP ∘ Prod.map (lmulM h₀) id := by
      funext p
      exact (Matrix.mul_assoc h₀ (Matrix.of p.1) (Matrix.of p.2)).symm
    rw [e, ← Measure.map_map hm ((lmul_meas h₀).prodMap measurable_id),
      ← Measure.map_prod_map _ _ (lmul_meas h₀) measurable_id, hWl h₀ hh₀, Measure.map_id]

  have leftN : ∀ m₀ ∈ Nset k r, ((μW.prod μN).map mulP).map (lmulM m₀) = (μW.prod μN).map mulP := by
    intro m₀ hm₀
    rw [Measure.map_map (lmul_meas m₀) hm]
    let g : Mt k r → Mt k r → Mt k r := fun h m => lmulM (jinv (Matrix.of h) * m₀ * Matrix.of h) m
    have hgm : Measurable (Function.uncurry g) := by
      have : Continuous (Function.uncurry g) := by
        show Continuous fun q : Mt k r × Mt k r =>
          ((jinv (Matrix.of q.1) * m₀ * Matrix.of q.1) * Matrix.of q.2 : Mx k r)
        exact (((jinv_cont.comp continuous_fst).matrix_mul continuous_const).matrix_mul
          continuous_fst).matrix_mul continuous_snd
      exact this.measurable
    have hg : ∀ᵐ h ∂μW, μN.map (g h) = μN := by
      rw [ae_iff]
      refine measure_mono_null (fun h hh => ?_) hWc
      intro hin
      apply hh
      have hc : jinv (Matrix.of h) * m₀ * Matrix.of h ∈ Nset k r := by
        rw [← jinv_eq hin.1]; exact hconj _ hin _ hm₀
      exact hNl _ hc
    have hT := MeasurePreserving.skew_product (MeasurePreserving.id μW) hgm hg
    have hae : (lmulM m₀ ∘ mulP : Mt k r × Mt k r → Mt k r) =ᵐ[μW.prod μN]
        mulP ∘ (fun p : Mt k r × Mt k r => (id p.1, g p.1 p.2)) := by
      filter_upwards [aeW] with p h1
      show m₀ * (Matrix.of p.1 * Matrix.of p.2) =
        Matrix.of p.1 * ((jinv (Matrix.of p.1) * m₀ * Matrix.of p.1) * Matrix.of p.2)
      have e := mul_jinv h1.1
      calc m₀ * (Matrix.of p.1 * Matrix.of p.2)
          = (Matrix.of p.1 * jinv (Matrix.of p.1)) * m₀ * Matrix.of p.1 * Matrix.of p.2 := by
            rw [e, Matrix.one_mul, Matrix.mul_assoc]
        _ = Matrix.of p.1 * ((jinv (Matrix.of p.1) * m₀ * Matrix.of p.1) * Matrix.of p.2) := by
            simp only [Matrix.mul_assoc]
    rw [Measure.map_congr hae, ← Measure.map_map hm hT.measurable, hT.map_eq]
  refine ⟨sigma_of_compact _ hfc, hρ0, hconc, ?_⟩
  rintro _ ⟨h₀, hh₀, m₀, hm₀, rfl⟩
  have e : (lmulM (h₀ * m₀) : Mt k r → Mt k r) = lmulM h₀ ∘ lmulM m₀ := by
    funext x; exact Matrix.mul_assoc h₀ m₀ (Matrix.of x)
  rw [e, ← Measure.map_map (lmul_meas h₀) (lmul_meas m₀), leftN m₀ hm₀, leftW h₀ hh₀]
end WlocSk.HM
