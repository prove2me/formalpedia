-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.BesselPositivity.inner_Bv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:39:24.591521+00:00
-- url     : https://prove2.me/submissions/67ebd5cc-903f-4d5b-8d5d-c8efae576f3c

import Definitions.hex_b5.hex_da.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JBePosA
import Definitions.hex_8c.hex_23.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JBePosB
import Theorems.hex_2f.hex_37.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BesselPositivity_mulS_mem
import Theorems.hex_61.hex_68.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BesselPositivity_intB
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_11.hex_09.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BesselPositivity_PiO_Lq
import Theorems.hex_40.hex_8c.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BesselPositivity_ae_SS
import Theorems.hex_20.hex_30.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BesselPositivity_aesm_of_contOn
import Theorems.hex_63.hex_8b.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BesselPositivity_bp_sf
import Theorems.hex_5d.hex_18.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BesselPositivity_contOn_PiO
import Theorems.hex_b7.hex_eb.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BesselPositivity_cont_sP
import Theorems.hex_89.hex_32.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BesselPositivity_inner_PiO
import Theorems.hex_c0.hex_f6.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BesselPositivity_isClosed_SS
import Theorems.hex_25.hex_24.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BesselPositivity_mp_Lq
import Theorems.hex_21.hex_e4.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BesselPositivity_sP_Lq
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
theorem _root_.solution (H : Hyp D) {c : Mat k r → ℂ} {C a : ℝ} (hc : Coef c C a) (ξ : Wp) {x : Mat k r}
    (hx : x ∈ GV k r) {q : Mt k r × Mt k r} (hq : q ∈ SS D.z) :
    ⟪PiO D q ξ, Bv D c ξ x⟫_ℂ = star (Aq D c ξ (x * sP q)) := by
  have := bp_sf D.haarW
  have := bp_sf D.haarN
  have hmp := mp_Lq D H.ci hq
  have hfi := intB D H hc ξ hx
  have hg_m : AEStronglyMeasurable (fun p => star (c (x * sP p)) * ⟪PiO D q ξ, PiO D p ξ⟫_ℂ)
      (D.μW.prod D.μN) := by
    refine aesm_of_contOn (isClosed_SS H.cw H.cn D.z) ?_ (ae_SS D)
    exact (continuous_star.comp_continuousOn (hc.cont.comp (continuous_const.matrix_mul cont_sP).continuousOn
      fun p hp => mulS_mem D H hx hp)).mul (continuousOn_const.inner (contOn_PiO D ξ))
  have e1 : ⟪PiO D q ξ, Bv D c ξ x⟫_ℂ =
      ∫ p, star (c (x * sP p)) * ⟪PiO D q ξ, PiO D p ξ⟫_ℂ ∂(D.μW.prod D.μN) := by
    rw [Bv, ← integral_inner hfi]
    congr 1; funext p; rw [inner_smul_right]
  have e2 := integral_map (μ := D.μW.prod D.μN) hmp.measurable.aemeasurable
    (f := fun p => star (c (x * sP p)) * ⟪PiO D q ξ, PiO D p ξ⟫_ℂ) (by rw [hmp.map_eq]; exact hg_m)
  rw [hmp.map_eq] at e2
  rw [e1, e2, Aq, ← starRingEnd_apply, ← integral_conj]
  refine integral_congr_ae ?_
  filter_upwards [ae_SS D] with p hp
  simp only [Kf]
  rw [sP_Lq hq, PiO_Lq D H.ea H.un hq hp, inner_PiO D hq, ← mul_assoc x (sP q) (sP p), map_mul,
    starRingEnd_apply, starRingEnd_apply, star_star]
end ReciprocityTheory.ChartRestriction.DS.Mult1.BesselPositivity
