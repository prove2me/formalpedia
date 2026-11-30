-- Prove2me | solution 1 for GlobalTheory.ThetaNullNormSquares.meanSquare_normalizedThetaTwoTorsion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T07:11:30.529773+00:00
-- url     : https://prove2.me/submissions/02adbc14-5e00-4dd6-aa8a-a9a98e6e5bc4

import Mathlib
import Definitions.hex_7f.hex_f5.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_JacobiThetaHalfCharacteristic
import Definitions.hex_c8.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaNormUnimodularLattice
import Definitions.hex_8c.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MeanSquareNormalizedThetaTwoTorsion
import Theorems.hex_b9.hex_75.Thm_GlobalTheory_ThetaNullNormSquares_lat_gen
import Theorems.hex_8c.hex_36.Thm_GlobalTheory_ThetaNullNormSquares_canTheta_eq
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_1c.hex_21.Thm_GlobalTheory_LatticeAreaBound_area_eq
import Theorems.hex_be.hex_15.Thm_GlobalTheory_OddThetaNorm_odd_theta_norm_canonical
import Theorems.hex_fa.hex_a6.Thm_GlobalTheory_OddThetaNorm_odd_theta_norm_smul
import Theorems.hex_10.hex_70.Thm_GlobalTheory_OddThetaNorm_odd_theta_norm_translate
import Theorems.hex_cb.hex_8f.Thm_GlobalTheory_OddThetaNorm_thetaTranslation_weighted_normSq_mul
import Theorems.hex_f9.hex_6c.Thm_GlobalTheory_OddTheta_area_eq
import Theorems.hex_aa.hex_ba.Thm_GlobalTheory_OddTheta_sgStar_laws
import Theorems.hex_33.hex_3e.Thm_P2M_GlobalTheory_IndefiniteRowSideFullHecke_JacobiThetaHalfCharacteristic_jacobiTheta__half_18bd3b7df034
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
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.OddThetaNorm
open scoped BigOperators UpperHalfPlane Real
open MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.ThetaNullNormSquares
open GlobalTheory.IndefiniteRowSideFullHecke.JacobiThetaHalfCharacteristic (thetaChar IsEvenChar IsPeriodLattice NormTheta0 jacobiTheta₂_half)
variable {Λ : AddSubgroup ℂ} {a : ℂ} {τ : ℍ} (ha : a ≠ 0)
  (h : ∀ x, x ∈ Λ ↔ ∃ m n : ℤ, a * (m * (τ : ℂ) + n) = x)
include ha h
namespace GlobalTheory.ThetaNullNormSquares
theorem _root_.solution {t : ℂ} (ht : t ∉ Λ) :
    0 < nrm1Sq Λ (GlobalTheory.Glob.IntegralWittCoefficients.th0 Λ t) ∧
    (nrm1Sq Λ (GlobalTheory.Glob.IntegralWittCoefficients.th0 Λ t))⁻¹ = Real.sqrt (2 * τ.im) *
      (‖oddTheta τ (t / a)‖ ^ 2 * Real.exp (-2 * π * (t / a).im ^ 2 / τ.im)) := by
  obtain ⟨⟨-, -, -, hU⟩, hz, -⟩ := GlobalTheory.OddTheta.sgStar_laws Λ (lat_gen ha h)
  obtain ⟨c, hc, hC⟩ := canTheta_eq ha h
  have hy := τ.im_pos
  have hn := norm_pos_iff.2 ha
  have k := odd_theta_norm_canonical ha h
  rw [show canTheta a τ = fun z => c * sgStar Λ z from funext hC, odd_theta_norm_smul] at k
  have th : GlobalTheory.Glob.IntegralWittCoefficients.th0 Λ t = fun z => (U1 Λ t (sgStar Λ) 0)⁻¹ * U1 Λ t (sgStar Λ) z :=
    funext fun z => div_eq_inv_mul _ _
  rw [th, odd_theta_norm_smul, odd_theta_norm_translate ha h hU, norm_inv, inv_pow]
  have hS : sgStar Λ t ≠ 0 := fun h0 => ht ((hz t).1 h0)
  have hU0 : U1 Λ t (sgStar Λ) 0 ≠ 0 := by
    simp [U1, hS, Complex.exp_ne_zero]
  have hval := thetaTranslation_weighted_normSq_mul Λ t (sgStar Λ) 0
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div,
    Real.exp_zero, mul_one, zero_add] at hval
  have hct := hC t
  rw [canTheta] at hct
  have hnorm : ‖c‖ ^ 2 * ‖U1 Λ t (sgStar Λ) 0‖ ^ 2 =
      ‖oddTheta τ (t / a)‖ ^ 2 * Real.exp (-2 * π * (t / a).im ^ 2 / τ.im) := by
    have e1 := congrArg (fun x => ‖x‖ ^ 2) hct
    simp only [norm_mul, mul_pow, Complex.norm_exp] at e1
    have ht' : t = a * (t / a) := by field_simp
    have hre : (π * (t / a) ^ 2 / (2 * τ.im) : ℂ).re =
        π * ((t / a).re ^ 2 - (t / a).im ^ 2) / (2 * τ.im) := by
      rw [show (2 * (τ.im : ℂ)) = ((2 * τ.im : ℝ) : ℂ) by push_cast; rfl, Complex.div_ofReal_re]
      simp [sq]
    have hnt : ‖t‖ ^ 2 = ‖a‖ ^ 2 * ((t / a).re ^ 2 + (t / a).im ^ 2) := by
      conv_lhs => rw [ht']
      rw [norm_mul, mul_pow, Complex.sq_norm (t / a), Complex.normSq_apply]
      ring
    have eX : Real.exp (π * (t / a) ^ 2 / (2 * τ.im) : ℂ).re ^ 2 *
        Real.exp (-π * ‖t‖ ^ 2 / area Λ) = Real.exp (-2 * π * (t / a).im ^ 2 / τ.im) := by
      rw [sq, ← Real.exp_add, ← Real.exp_add, hre, hnt, LatticeAreaBound.area_eq ha h]
      congr 1
      field_simp
      ring
    rw [hval, ← mul_assoc, ← e1, ← eX]
    ring
  have hNpos : 0 < nrm1Sq Λ (sgStar Λ) := by
    have h1 : 0 < ‖c‖ ^ 2 * nrm1Sq Λ (sgStar Λ) := by rw [k]; positivity
    exact (pos_iff_pos_of_mul_pos h1).1 (by positivity)
  have hP : 0 < ‖U1 Λ t (sgStar Λ) 0‖ ^ 2 := by positivity
  refine ⟨by positivity, ?_⟩
  rw [← hnorm]
  have hs : 0 < Real.sqrt (2 * τ.im) := by positivity
  have hc2 : 0 < ‖c‖ ^ 2 := by positivity
  set N := nrm1Sq Λ (sgStar Λ)
  set P := ‖U1 Λ t (sgStar Λ) 0‖ ^ 2
  set s := Real.sqrt (2 * τ.im)
  set C := ‖c‖ ^ 2
  rw [mul_inv, inv_inv, show N⁻¹ = C * s by
    rw [inv_eq_iff_eq_inv, eq_comm, inv_eq_iff_eq_inv]
    field_simp at k ⊢
    linarith]
  ring
end GlobalTheory.ThetaNullNormSquares
