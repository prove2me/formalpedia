-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.CurveContinuity.int_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T15:20:21.942909+00:00
-- url     : https://prove2.me/submissions/4088e59e-03eb-474c-81a3-83c2b5400b78

import Definitions.hex_02.hex_a3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_PsiDatumStatement
import Definitions.hex_a9.hex_cf.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_SpectralGap_ContinuousBlkWConj
import Definitions.hex_57.hex_ed.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ReproducingKernels_IntSOfSIntFin
import Definitions.hex_91.hex_a3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_InHolds
import Definitions.hex_b2.hex_89.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_HermitianMeasures_JSIntFin
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_93.hex_a1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_SmoothMatrixMaps_ContinuousSecondMatrix
import Theorems.hex_c1.hex_2d.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_CurveContinuity_frob_mul_le
import Theorems.hex_ae.hex_78.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_CurveContinuity_frob_nonneg
import Theorems.hex_e2.hex_66.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_CurveContinuity_frob_cont
import Theorems.hex_16.hex_04.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_CurveContinuity_gN_eq_frob
import Theorems.hex_65.hex_2b.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_CurveContinuity_frob_pos
import Theorems.hex_b8.hex_26.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_CurveContinuity_ne_zero_of_inUJ
import Theorems.hex_88.hex_bb.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_CurveContinuity_one_mem_UH
import Theorems.hex_8e.hex_e6.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_Lap_CurveContinuity_uh_mul__9048a051b264
import Theorems.hex_fe.hex_12.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_CurveContinuity_inUJ_conj
import Theorems.hex_87.hex_b3.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_CurveContinuity_ae_supp
import Theorems.hex_34.hex_8e.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_CurveContinuity_cont_gp
import Theorems.hex_e7.hex_05.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_CurveContinuity_bS_nonneg
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_26.hex_93.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_gN_eq_frob
import Theorems.hex_a3.hex_2e.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_mp
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_04.hex_bd.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_S0_IntS_bS_nonneg
import Theorems.hex_0a.hex_6e.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_S0_IntS_gN_eq_frob
import Theorems.hex_ed.hex_1f.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_S0_IntS_intS_of_sIntFin
import Theorems.hex_c5.hex_58.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_S0_sIntFin
import Theorems.hex_27.hex_48.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_multiplicity_one_hypotheses_hold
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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
open MeasureTheory Matrix Filter Topology
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap
open ReciprocityTheory.ChartRestriction.DS.Lap.CurveContinuity
open Formalism.QuantumDeterminants
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {z : Fin (2 * r + k + 1) → ℂ} {μW μN : Measure (Mt k r)}
variable {u : Fin k → ℝ} {Vp : Type} [NormedAddCommGroup Vp] [InnerProductSpace ℂ Vp] [CompleteSpace Vp]
  {c : Fin r → ℂ} {π : Mat k r → (Vp →L[ℂ] Vp)}
namespace ReciprocityTheory.ChartRestriction.DS.Lap.CurveContinuity
theorem _root_.solution {ε : Fin (2 * r + k + 1) → Bool} {P : Mat k r} (hP : Formalism.MainNotions.S.IsCayley k r ε P)
    (hB : IsBData z c u π μW μN) {x : Mat k r} (hx : x ∈ UH (Hpk k r)) (a : ℝ) (hb : S0.bS k r < a - 1) :
    Integrable (fun p : Mt k r × Mt k r => frob (P * (Matrix.of p.1 * Matrix.of p.2 * x) * P⁻¹) ^ (1 - a))
      (μW.prod μN) := by
  obtain ⟨hz, hT, hc, hπ, hW, hN⟩ := hB
  have hIS := S0.IntS.intS_of_sIntFin (Mult1.S0.sIntFin Mult1.multiplicity_one_hypotheses_hold)
  have hI := hIS k r z μW μN hz hT hW hN 1 (one_mem_UH k r) x hx (a - 1) hb
  have hd : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP.1
  set K := frob P⁻¹ * frob P with hKdef
  have hK : ∀ g : Mat k r, frob g ≤ K * frob (P * g * P⁻¹) := by
    intro g
    have hg : P⁻¹ * (P * g * P⁻¹) * P = g := by
      simp [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hd, Matrix.nonsing_inv_mul_cancel_left _ _ hd]
    calc frob g = frob (P⁻¹ * (P * g * P⁻¹) * P) := by rw [hg]
      _ ≤ frob P⁻¹ * frob (P * g * P⁻¹) * frob P :=
          (frob_mul_le _ _).trans (mul_le_mul_of_nonneg_right (frob_mul_le _ _) (frob_nonneg _))
      _ = K * frob (P * g * P⁻¹) := by rw [hKdef]; ring_nf
  have ha1 : 1 ≤ a := by linarith [bS_nonneg (k := k) (r := r)]
  refine Integrable.mono' (hI.const_mul (K ^ (a - 1))) ?_ ?_
  · exact ((frob_cont.comp (cont_gp P x)).measurable.pow_const _).aestronglyMeasurable
  · filter_upwards [ae_supp hW hN] with p hp
    have hgU : Matrix.of p.1 * Matrix.of p.2 * x ∈ UH (Hpk k r) := uh_mul' (uh_mul' hp.1.1 hp.2.1) hx
    have hJ := inUJ_conj hP hgU
    have hn : 0 < 2 * r + k + 1 := by omega
    have hG0 : 0 < frob (P * (Matrix.of p.1 * Matrix.of p.2 * x) * P⁻¹) := frob_pos _ (ne_zero_of_inUJ hn hJ)
    have hg0 : 0 < frob (Matrix.of p.1 * Matrix.of p.2 * x) := by
      refine frob_pos _ ?_
      intro h
      apply ne_zero_of_inUJ hn hJ
      rw [h]; simp
    have hKg := hK (Matrix.of p.1 * Matrix.of p.2 * x)
    have hK0 : 0 < K := by
      by_contra hle
      push Not at hle
      have : K * frob (P * (Matrix.of p.1 * Matrix.of p.2 * x) * P⁻¹) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hle hG0.le
      linarith
    have hle : frob (Matrix.of p.1 * Matrix.of p.2 * x) / K ≤
        frob (P * (Matrix.of p.1 * Matrix.of p.2 * x) * P⁻¹) := by
      rw [div_le_iff₀ hK0]; linarith
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hG0.le _)]
    calc frob (P * (Matrix.of p.1 * Matrix.of p.2 * x) * P⁻¹) ^ (1 - a)
        ≤ (frob (Matrix.of p.1 * Matrix.of p.2 * x) / K) ^ (1 - a) :=
          Real.rpow_le_rpow_of_nonpos (div_pos hg0 hK0) hle (by linarith)
      _ = K ^ (a - 1) * Formalism.FourierDecayAlt.B.gN ((1 : Mat k r)⁻¹ * (Matrix.of p.1 * Matrix.of p.2 * x)) ^ (-(a - 1)) := by
          rw [inv_one, Matrix.one_mul, gN_eq_frob, Real.div_rpow hg0.le hK0.le, neg_sub, div_eq_mul_inv,
            ← Real.rpow_neg hK0.le, neg_sub, mul_comm]
end ReciprocityTheory.ChartRestriction.DS.Lap.CurveContinuity
