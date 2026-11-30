-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.BesselPositivity.fold
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:05:43.660297+00:00
-- url     : https://prove2.me/submissions/52cf5543-bec2-477e-8db7-e2ddd5099b80

import Definitions.hex_b5.hex_da.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JBePosA
import Definitions.hex_8c.hex_23.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JBePosB
import Theorems.hex_75.hex_7b.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BesselPositivity_meas_bet_inv
import Theorems.hex_71.hex_57.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BesselPositivity_norm_bet
import Theorems.hex_e0.hex_54.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BesselPositivity_intBinv
import Theorems.hex_fb.hex_4e.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BesselPositivity_norm1
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_40.hex_8c.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BesselPositivity_ae_SS
import Theorems.hex_02.hex_94.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BesselPositivity_bp_ae_mem
import Theorems.hex_63.hex_8b.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BesselPositivity_bp_sf
import Theorems.hex_08.hex_25.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BesselPositivity_mp_Tm
import Theorems.hex_b4.hex_6b.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BesselPositivity_mul_inv_G
import Theorems.hex_c0.hex_3f.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BesselPositivity_sP_mem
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
open scoped InnerProductSpace ENNReal ComplexConjugate
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.BesselPositivity
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 ReciprocityTheory.ChartRestriction.DS.Mult1
variable {k r : ℕ}
variable {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
  (D : RealPlaceData k r Wp Wp)
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.BesselPositivity
theorem _root_.solution (H : Hyp D) {φ : Mat k r → ℂ} (hφ : Integrable (fun g : Mt k r => φ (Matrix.of g)) D.μG) :
    ∫ g, φ (Matrix.of g) ∂D.μG =
      ∫ g, (bet D (Matrix.of g) : ℂ) * ∫ q, φ (Matrix.of g * sP q) ∂(D.μW.prod D.μN) ∂D.μG := by
  have := bp_sf D.haarG
  have := bp_sf D.haarW
  have := bp_sf D.haarN
  set Φ : Mt k r × (Mt k r × Mt k r) → ℂ :=
    fun w => φ (Matrix.of w.1) * (bet D (Matrix.of w.1 * (sP w.2)⁻¹) : ℂ) with hΦ_def
  have hΦm : AEStronglyMeasurable Φ (D.μG.prod (D.μW.prod D.μN)) :=
    (hφ.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
      (Complex.measurable_ofReal.comp (meas_bet_inv D)).aestronglyMeasurable
  have hΦ : Integrable Φ (D.μG.prod (D.μW.prod D.μN)) := by
    rw [integrable_prod_iff hΦm]
    constructor
    · filter_upwards [bp_ae_mem D.haarG] with g hg
      simp only [hΦ_def]
      exact (Integrable.ofReal (𝕜 := ℂ) (intBinv D H hg)).const_mul (φ (Matrix.of g))
    · refine hφ.norm.congr ?_
      filter_upwards [bp_ae_mem D.haarG] with g hg
      simp only [hΦ_def, norm_mul, norm_bet]
      rw [integral_const_mul, norm1 D H hg, mul_one]
  have hmp := mp_Tm D H.cg
  have hT : Integrable (Φ ∘ Tm) (D.μG.prod (D.μW.prod D.μN)) := hmp.integrable_comp_of_integrable hΦ
  have eT := integral_map (μ := D.μG.prod (D.μW.prod D.μN)) hmp.measurable.aemeasurable (f := Φ)
    (by rw [hmp.map_eq]; exact hΦm)
  rw [hmp.map_eq] at eT
  calc ∫ g, φ (Matrix.of g) ∂D.μG = ∫ g, ∫ q, Φ (g, q) ∂(D.μW.prod D.μN) ∂D.μG := by
        refine integral_congr_ae ?_
        filter_upwards [bp_ae_mem D.haarG] with g hg
        simp only [hΦ_def]
        rw [integral_const_mul, integral_complex_ofReal, norm1 D H hg, Complex.ofReal_one, mul_one]
    _ = ∫ w, Φ w ∂(D.μG.prod (D.μW.prod D.μN)) := (integral_prod Φ hΦ).symm
    _ = ∫ w, (Φ ∘ Tm) w ∂(D.μG.prod (D.μW.prod D.μN)) := eT
    _ = ∫ g, ∫ q, (Φ ∘ Tm) (g, q) ∂(D.μW.prod D.μN) ∂D.μG := integral_prod _ hT
    _ = _ := by
        refine integral_congr_ae ?_
        filter_upwards [bp_ae_mem D.haarG] with g hg
        rw [← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [ae_SS D] with q hq
        show φ (Matrix.of g * sP q) * (bet D (Matrix.of g * sP q * (sP q)⁻¹) : ℂ) =
          (bet D (Matrix.of g) : ℂ) * φ (Matrix.of g * sP q)
        rw [mul_assoc (Matrix.of g : Mat k r), mul_inv_G (sP_mem H.cg hq), mul_one, mul_comm]
end ReciprocityTheory.ChartRestriction.DS.Mult1.BesselPositivity
