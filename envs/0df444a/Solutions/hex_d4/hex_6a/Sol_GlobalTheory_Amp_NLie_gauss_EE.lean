-- Prove2me | solution 1 for GlobalTheory.Amp.NLie.gauss_EE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T04:19:23.584323+00:00
-- url     : https://prove2.me/submissions/fd886338-f8bf-468f-baf3-78819b3ee07e

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_96.hex_21.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnipotentLeviRadicalCoordsHomeomorph
import Definitions.hex_88.hex_85.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarLieIsHaarOnUnipotentRadicalStatement
import Definitions.hex_66.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ClosedSubgroupBesselUnitaryHaarUniqueStatement
import Definitions.hex_74.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DensityInChartStatement
import Definitions.hex_72.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagUnipotentLebesgueMeasureIsHaarOnStatement
import Definitions.hex_9d.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PowApplyEqZeroOfStrictUpper
import Definitions.hex_53.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarLieNilpotentEqLebesgue
import Theorems.hex_55.hex_f8.Thm_GlobalTheory_Amp_NLie_card_UT
import Theorems.hex_3a.hex_4e.Thm_GlobalTheory_Amp_NLie_norm_Dm
import Theorems.hex_f8.hex_1c.Thm_GlobalTheory_Amp_NLie_LL_val
import Theorems.hex_f7.hex_70.Thm_GlobalTheory_Amp_NLie_gauss_pi
import Theorems.hex_c3.hex_b4.Thm_GlobalTheory_Amp_NLie_gaussian_integral_complex_matrix
import Theorems.hex_b5.hex_8d.Thm_GlobalTheory_Amp_NLie_gauss_re
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
open MeasureTheory Matrix Filter Topology Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp GlobalTheory.Amp.NCoord
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.NLie
variable {k r : ℕ}
namespace GlobalTheory.Amp.NLie
theorem _root_.solution : ∫ v : EE k r, Real.exp (-1 * ‖LL k r v‖ ^ 2) =
    (Real.pi / 2) ^ (r * (k + 1) + r * (r - 1)) * √Real.pi ^ r := by
  have : ∀ v : EE k r, Real.exp (-1 * ‖LL k r v‖ ^ 2) = Real.exp (-(2 * ∑ p, ‖v.1 p‖ ^ 2)) *
      (fun q : PPar k r => Real.exp (-(2 * ∑ b, ∑ j, ‖q.1 b j‖ ^ 2)) *
        (fun w : (UT r → ℂ) × (Fin r → ℝ) => Real.exp (-(2 * ∑ p, ‖w.1 p‖ ^ 2)) * Real.exp (-(∑ a, w.2 a ^ 2))) q.2)
          v.2 := fun v => by
    rw [Submodule.coe_norm, LL_val, norm_Dm]
    simp only [← Real.exp_add]
    congr 1; ring
  simp only [this]
  rw [Measure.volume_eq_prod, integral_prod_mul (fun x : UT r → ℂ => Real.exp (-(2 * ∑ p, ‖x p‖ ^ 2)))
      (fun q : PPar k r => Real.exp (-(2 * ∑ b, ∑ j, ‖q.1 b j‖ ^ 2)) *
        (Real.exp (-(2 * ∑ p, ‖q.2.1 p‖ ^ 2)) * Real.exp (-(∑ a, q.2.2 a ^ 2)))),
    Measure.volume_eq_prod, integral_prod_mul (fun x : Fin r → Fin (k + 1) → ℂ => Real.exp (-(2 * ∑ b, ∑ j, ‖x b j‖ ^ 2)))
      (fun w : (UT r → ℂ) × (Fin r → ℝ) => Real.exp (-(2 * ∑ p, ‖w.1 p‖ ^ 2)) * Real.exp (-(∑ a, w.2 a ^ 2))),
    Measure.volume_eq_prod, integral_prod_mul (fun x : UT r → ℂ => Real.exp (-(2 * ∑ p, ‖x p‖ ^ 2)))
      (fun x : Fin r → ℝ => Real.exp (-(∑ a, x a ^ 2))), gauss_pi, gaussian_integral_complex_matrix, gauss_re, ← card_UT]
  simp only [Fintype.card_fin]
  ring
end GlobalTheory.Amp.NLie
