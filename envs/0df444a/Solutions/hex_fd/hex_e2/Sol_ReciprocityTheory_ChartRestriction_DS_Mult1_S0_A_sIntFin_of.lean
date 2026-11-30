-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.S0.A.sIntFin_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T14:24:31.740737+00:00
-- url     : https://prove2.me/submissions/1d0d3c27-5dbb-4945-9338-19c215ccc2f3

import Definitions.hex_31.hex_09.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_HermitianMeasures_NIntAtZero
import Definitions.hex_66.hex_aa.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_HermitianMeasures_HaarUp
import Definitions.hex_11.hex_a7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_HermitianMeasures_SIntFinA
import Theorems.hex_28.hex_9d.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_S0_A_sfa_gN_mul_le
import Theorems.hex_3b.hex_24.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_S0_A_sfa_continuous_gN
import Theorems.hex_54.hex_ee.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_S0_A_sfa_rpow_bound
import Theorems.hex_20.hex_ce.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_S0_A_gN_inv_bounded_on_UWset
import Theorems.hex_be.hex_7e.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_S0_A_dimN_lt_of_bS_lt
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_74.hex_1f.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_S0_A_haarUp_N
import Theorems.hex_16.hex_32.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_S0_A_haar_measure_univ_lt_infinity_of_compactW
import Theorems.hex_83.hex_1c.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_S0_A_isHaarOn_fourier_of_isHaarOn_main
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
open MeasureTheory Matrix
open scoped ENNReal NNReal InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.S0 ReciprocityTheory.ChartRestriction.DS.Mult1.S0.A
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.S0.A
theorem _root_.solution (hSF : HaarUniqueSF) (hCW : ClosedW) (hCpW : CompactW) (hHW : HaarWExists) (hCN : ClosedN)
    (hHN : HaarNExists) (hGL : GNLower) (hNI : ∀ k r, NIntAt k r) : SIntFin := by
  intro k r z μW μN hz hT hW hN b hb
  have hbS : 0 ≤ bS k r := by unfold bS; positivity
  have hb0 : 0 ≤ b := by linarith
  have hWH := isHaarOn_fourier_of_isHaarOn_main hSF hCW hHW hz hT hW
  have hNH := haarUp_N hSF hCN hHN hN
  have : SigmaFinite μW := hW.1
  have : SigmaFinite μN := hN.1
  obtain ⟨C, hC0, hC⟩ := gN_inv_bounded_on_UWset hCW hCpW hz hT
  have hfin := hNI k r μN hNH b (dimN_lt_of_bS_lt hb)
  have hWfin := haar_measure_univ_lt_infinity_of_compactW hCpW hz hT hWH
  set g : Mt k r → ℝ≥0∞ := fun x => ENNReal.ofReal (gN (Matrix.of x) ^ (-b)) with hg
  have hc : Continuous (fun x : Mt k r => gN (Matrix.of x)) := sfa_continuous_gN
  have hgm : Measurable g := ENNReal.measurable_ofReal.comp (hc.measurable.pow_const _)
  have hWae : ∀ᵐ x : Mt k r ∂μW, x ∈ (UWset k r z : Set (Mt k r)) := by rw [ae_iff]; exact hWH.conc
  have hNae : ∀ᵐ x : Mt k r ∂μN, x ∈ (Nset k r : Set (Mt k r)) := by rw [ae_iff]; exact hNH.conc
  have hP : ∀ᵐ p : Mt k r × Mt k r ∂(μW.prod μN), p.1 ∈ (UWset k r z : Set (Mt k r)) ∧
      p.2 ∈ (Nset k r : Set (Mt k r)) :=
    (Measure.quasiMeasurePreserving_fst.ae hWae).and (Measure.quasiMeasurePreserving_snd.ae hNae)
  have main : ∀ F : Mt k r × Mt k r → ℝ≥0∞,
      (∀ᵐ p ∂(μW.prod μN), F p ≤ (fun _ : Mt k r => ENNReal.ofReal (C ^ b)) p.1 * g p.2) →
      ∫⁻ p, F p ∂(μW.prod μN) < ∞ := by
    intro F hF
    refine lt_of_le_of_lt (lintegral_mono_ae hF) ?_
    rw [lintegral_prod_mul aemeasurable_const hgm.aemeasurable, lintegral_const]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hWfin) hfin
  have hm1 : ∀ m : Mt k r, m ∈ Nset k r → 1 ≤ gN (Matrix.of m) := fun m hm => hGL k r _ hm.1
  refine ⟨main _ ?_, main _ ?_⟩
  · filter_upwards [hP] with p hp
    have hu : IsUnit (Matrix.of p.1 : Mat k r).det := (hCW k r z).unit _ hp.1
    have hle : gN (Matrix.of p.2) ≤ C * gN (Matrix.of p.1 * Matrix.of p.2) := by
      calc gN (Matrix.of p.2) = gN ((Matrix.of p.1)⁻¹ * (Matrix.of p.1 * Matrix.of p.2)) := by
            rw [Matrix.nonsing_inv_mul_cancel_left _ _ hu]
        _ ≤ gN (Matrix.of p.1)⁻¹ * gN (Matrix.of p.1 * Matrix.of p.2) := sfa_gN_mul_le _ _
        _ ≤ C * gN (Matrix.of p.1 * Matrix.of p.2) :=
            mul_le_mul_of_nonneg_right (hC _ hp.1) (Real.sqrt_nonneg _)
    have := sfa_rpow_bound (hm1 _ hp.2) hC0 hb0 hle
    simp only [hg]
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hC0.le _)]
    exact ENNReal.ofReal_le_ofReal this
  · filter_upwards [hP] with p hp
    have hu : IsUnit (Matrix.of p.1 : Mat k r).det := (hCW k r z).unit _ hp.1
    have hle : gN (Matrix.of p.2) ≤ C * gN (Matrix.of p.2 * Matrix.of p.1) := by
      calc gN (Matrix.of p.2) = gN ((Matrix.of p.2 * Matrix.of p.1) * (Matrix.of p.1)⁻¹) := by
            rw [Matrix.mul_nonsing_inv_cancel_right _ _ hu]
        _ ≤ gN (Matrix.of p.2 * Matrix.of p.1) * gN (Matrix.of p.1)⁻¹ := sfa_gN_mul_le _ _
        _ ≤ gN (Matrix.of p.2 * Matrix.of p.1) * C :=
            mul_le_mul_of_nonneg_left (hC _ hp.1) (Real.sqrt_nonneg _)
        _ = C * gN (Matrix.of p.2 * Matrix.of p.1) := mul_comm _ _
    have := sfa_rpow_bound (hm1 _ hp.2) hC0 hb0 hle
    simp only [hg]
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hC0.le _)]
    exact ENNReal.ofReal_le_ofReal this
end ReciprocityTheory.ChartRestriction.DS.Mult1.S0.A
