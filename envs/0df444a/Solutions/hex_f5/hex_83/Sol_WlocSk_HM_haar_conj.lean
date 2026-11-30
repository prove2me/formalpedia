-- Prove2me | solution 1 for WlocSk.HM.haar_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T18:19:43.634207+00:00
-- url     : https://prove2.me/submissions/8a1f5eb5-a460-4813-91fd-6a5469882f27

import Definitions.hex_1b.hex_c0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_StarOfInv
import Definitions.hex_9b.hex_70.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_ProductDecompositionHolds
import Definitions.hex_f3.hex_98.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_DDMulApply
import Definitions.hex_46.hex_6f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_NilradicalUnimodularConjInvariant
import Theorems.hex_24.hex_f4.Thm_WlocSk_HM_auto_scalar
import Theorems.hex_82.hex_b9.Thm_WlocSk_HM_conjW_cont
import Theorems.hex_c8.hex_2e.Thm_WlocSk_HM_conjW_symm_cont
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_36.hex_d9.Thm_Formalism_FourierDecayAlt_P_B2x3_compactW
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_61.hex_46.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_prod
import Theorems.hex_be.hex_6d.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_isUnit_of_uh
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
import Theorems.hex_14.hex_0f.Thm_WlocSk_Grp_inv_mem
import Theorems.hex_ef.hex_df.Thm_WlocSk_Grp_mul_mem
import Theorems.hex_c0.hex_26.Thm_WlocSk_Grp_one_mem
import Theorems.hex_92.hex_39.Thm_WlocSk_HM_compactW
import Theorems.hex_29.hex_ed.Thm_WlocSk_HM_jinv_cont
import Theorems.hex_d3.hex_c0.Thm_WlocSk_HM_jinv_eq
import Theorems.hex_b9.hex_3b.Thm_WlocSk_HM_uw_clsub
import Theorems.hex_a8.hex_8c.Thm_WlocSk_UnitaryGroupBasics_isUnit_of_uh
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
open MeasureTheory Matrix Topology Filter
open scoped ENNReal NNReal Pointwise
open WlocSk WlocSk.HM
open Formalism.QuantumDeterminants Formalism.MainNotions.S
variable {k r : ℕ}
namespace WlocSk.HM
theorem _root_.solution (z : Fin (2 * r + k + 1) → ℂ) (hz : inWb k r z) (hT : 0 < Tz k r z) (h : Mx k r)
    (hh : h ∈ UWset k r z) :
    Measure.map (conjW z hz hT h hh) (Measure.haar : Measure (GN k r)) = Measure.haar := by
  have he := conjW_cont z hz hT h hh
  have hs := conjW_symm_cont z hz hT h hh
  obtain ⟨s, -, hEq⟩ := auto_scalar (conjW z hz hT h hh) he hs
  have hu := isUnit_of_uh hh.1
  have hW := uw_clsub (k := k) (r := r) z
  obtain ⟨K, hK, hKn⟩ := exists_compact_mem_nhds (1 : GN k r)
  let F : Mx k r × Mx k r → Mx k r := fun p => p.1 * p.2 * jinv p.1
  have hF : Continuous F := (continuous_fst.matrix_mul continuous_snd).matrix_mul (jinv_cont.comp continuous_fst)
  let K' : Set (GN k r) := Grp.val ⁻¹' (F '' ((UWset k r z : Set (Mx k r)) ×ˢ (Grp.val '' K)))
  have hK' : IsCompact K' :=
    Grp.emb.isCompact_preimage (((compactW z hz hT).prod (hK.image Grp.emb.continuous)).image hF)
  have memK' : ∀ y : GN k r, y ∈ K' ↔ ∃ h' ∈ UWset k r z, ∃ x ∈ K, y.val = h' * x.val * h'⁻¹ := by
    intro y
    constructor
    · rintro ⟨⟨h', v⟩, ⟨hh', x, hx, rfl⟩, hy⟩
      refine ⟨h', hh', x, hx, ?_⟩
      rw [jinv_eq hh'.1]
      exact hy.symm
    · rintro ⟨h', hh', x, hx, hy⟩
      refine ⟨(h', x.val), ⟨hh', x, hx, rfl⟩, ?_⟩
      show h' * x.val * jinv h' = y.val
      rw [← jinv_eq hh'.1, hy]
  have hKK : K ⊆ K' := by
    intro x hx
    rw [memK']
    refine ⟨1, hW.one_mem, x, hx, ?_⟩
    rw [inv_one, Matrix.one_mul, Matrix.mul_one]
  have hpre : (conjW z hz hT h hh) ⁻¹' K' = K' := by
    ext g
    rw [Set.mem_preimage, memK', memK']
    have e1 : h * h⁻¹ = 1 := Matrix.mul_nonsing_inv h hu
    constructor
    · rintro ⟨h', hh', x, hx, hy⟩
      have hy' : h⁻¹ * g.val * h = h' * x.val * h'⁻¹ := hy
      refine ⟨h * h', hW.mul_mem _ hh _ hh', x, hx, ?_⟩
      rw [Matrix.mul_inv_rev]
      calc g.val = (h * h⁻¹) * g.val * (h * h⁻¹) := by rw [e1, Matrix.one_mul, Matrix.mul_one]
        _ = h * (h⁻¹ * g.val * h) * h⁻¹ := by simp only [Matrix.mul_assoc]
        _ = h * (h' * x.val * h'⁻¹) * h⁻¹ := by rw [hy']
        _ = h * h' * x.val * (h'⁻¹ * h⁻¹) := by simp only [Matrix.mul_assoc]
    · rintro ⟨h', hh', x, hx, hy⟩
      refine ⟨h⁻¹ * h', hW.mul_mem _ (hW.inv_mem h hh) _ hh', x, hx, ?_⟩
      show h⁻¹ * g.val * h = h⁻¹ * h' * x.val * (h⁻¹ * h')⁻¹
      rw [Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv h hu, hy]
      simp only [Matrix.mul_assoc]
  have hK0 : (Measure.haar : Measure (GN k r)) K' ≠ 0 :=
    (lt_of_lt_of_le (Measure.measure_pos_of_mem_nhds _ hKn) (measure_mono hKK)).ne'
  have hKt : (Measure.haar : Measure (GN k r)) K' ≠ ∞ := hK'.measure_lt_top.ne
  have ev := congrArg (fun ν : Measure (GN k r) => ν K') hEq
  simp only [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul] at ev
  rw [Measure.map_apply he.measurable hK'.isClosed.measurableSet, hpre] at ev
  have hs1 : s = 1 := by
    have h2 : (s : ℝ≥0∞) * (Measure.haar : Measure (GN k r)) K' = 1 * (Measure.haar : Measure (GN k r)) K' := by
      rw [one_mul]; exact ev.symm
    exact ENNReal.coe_eq_one.mp ((ENNReal.mul_left_inj hK0 hKt).mp h2)
  rw [hEq, hs1, one_smul]
end WlocSk.HM
