-- Prove2me | solution 1 for GlobalTheory.OddThetaNorm.odd_theta_norm_sigma_star
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T06:37:36.903135+00:00
-- url     : https://prove2.me/submissions/e3e7d70b-d3db-480d-be04-457b80353751

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_47.hex_21.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AreaBoundedOfDiscrEqOne
import Definitions.hex_4e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaFunctionExistenceUniqueness
import Definitions.hex_ca.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_LintegralLintegralNormSqRiemannTheta
import Definitions.hex_9f.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_DifferentiableAtDerivAtZero
import Definitions.hex_c8.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaNormUnimodularLattice
import Theorems.hex_14.hex_c1.Thm_GlobalTheory_OddThetaNorm_differentiable_canTheta
import Theorems.hex_d5.hex_a8.Thm_GlobalTheory_OddThetaNorm_deriv_canTheta
import Theorems.hex_84.hex_ba.Thm_GlobalTheory_OddThetaNorm_thetaTranslation_canonicalOddTheta_lattice
import Theorems.hex_fa.hex_a6.Thm_GlobalTheory_OddThetaNorm_odd_theta_norm_smul
import Theorems.hex_10.hex_70.Thm_GlobalTheory_OddThetaNorm_odd_theta_norm_translate
import Theorems.hex_be.hex_15.Thm_GlobalTheory_OddThetaNorm_odd_theta_norm_canonical
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_d7.hex_bd.Thm_GlobalTheory_JacobiDeriv_deriv_thetaChar_pow_eight
import Theorems.hex_1c.hex_21.Thm_GlobalTheory_LatticeAreaBound_area_eq
import Theorems.hex_c7.hex_0b.Thm_GlobalTheory_LatticeAreaBound_discr_eq
import Theorems.hex_f9.hex_6c.Thm_GlobalTheory_OddTheta_area_eq
import Theorems.hex_aa.hex_ba.Thm_GlobalTheory_OddTheta_sgStar_laws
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
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators UpperHalfPlane Real Pointwise
open MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.OddThetaNorm
namespace GlobalTheory.OddThetaNorm
theorem _root_.solution : ∀ (Λ : AddSubgroup ℂ), (∃ w₁ w₂ : ℂ, LinearIndependent ℝ ![w₁, w₂] ∧ Λ = AddSubgroup.closure {w₁, w₂}) → TaylorLogMetric.discr Λ = 1 → nrm1Sq Λ (sgStar Λ) ^ 2 = 2 * Real.pi ^ 2 / area Λ ∧ ∀ t, U1 Λ t (sgStar Λ) 0 ≠ 0 → nrm1Sq Λ (GL3Theta.th0 Λ t) = nrm1Sq Λ (sgStar Λ) / ‖U1 Λ t (sgStar Λ) 0‖ ^ 2 := by
  intro Λ hΛ hd
  obtain ⟨⟨-, -, -, hU⟩, -, huniq, -⟩ := GlobalTheory.OddTheta.sgStar_laws Λ hΛ
  obtain ⟨w₁, w₂, hi, hΛ⟩ := hΛ
  let L : PeriodPair := ⟨w₁, w₂, hi⟩
  have hL : ∀ z, z ∈ Λ ↔ z ∈ L.lattice := fun z => by
    rw [hΛ, AddSubgroup.mem_closure_pair, PeriodPair.mem_lattice]
    simp [L]
  obtain ⟨a, τ, ha, h'⟩ := exists_lattice_eq_mul_tau L
  have h := fun x => (hL x).trans (h' x)
  have hy := τ.im_pos
  have hn := norm_pos_iff.2 ha
  have hπ := Real.pi_pos
  refine ⟨?_, fun t _ => ?_⟩
  · rw [LatticeAreaBound.discr_eq L _ hL, ← latticeCurve_Δ,
      latticeCurve_Δ_eq_discriminant ha h'] at hd
    have hπ' : ‖(2 * π : ℂ)‖ = 2 * π := by simp [hπ.le]
    have e := congrArg norm hd
    rw [norm_mul, norm_pow, norm_div, hπ', norm_one, div_pow, div_mul_eq_mul_div,
      div_eq_one_iff_eq (by positivity)] at e
    have j := congrArg norm (JacobiDeriv.deriv_thetaChar_pow_eight τ)
    rw [norm_mul, norm_pow, norm_pow, hπ'] at j
    change ‖deriv (oddTheta τ) 0‖ ^ 8 = _ at j
    have hG : canTheta a τ = fun z => deriv (canTheta a τ) 0 * sgStar Λ z :=
      funext (huniq _ (differentiable_canTheta a τ) (thetaTranslation_canonicalOddTheta_lattice ha h))
    have k := odd_theta_norm_canonical ha h
    rw [hG, odd_theta_norm_smul, deriv_canTheta, norm_div] at k
    set d := ‖deriv (oddTheta τ) 0‖
    have hd4 : d ^ 4 * (2 * π) ^ 2 = ‖a‖ ^ 6 := by
      refine (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).1 ?_
      linear_combination (2 * π) ^ 4 * j + e
    have k2 : ((d / ‖a‖) ^ 2 * nrm1Sq Λ (sgStar Λ)) ^ 2 = (2 * τ.im)⁻¹ := by
      rw [k, inv_pow, Real.sq_sqrt (by positivity)]
    rw [LatticeAreaBound.area_eq ha h]
    generalize nrm1Sq Λ (sgStar Λ) = N at k2 ⊢
    field_simp at k2 ⊢
    refine mul_left_cancel₀ (pow_pos hn 4).ne' ?_
    linear_combination 2 * π ^ 2 * k2 - N ^ 2 * τ.im * hd4
  · have : GL3Theta.th0 Λ t = fun z => (U1 Λ t (sgStar Λ) 0)⁻¹ * U1 Λ t (sgStar Λ) z :=
      funext fun z => div_eq_inv_mul _ _
    rw [this, odd_theta_norm_smul, odd_theta_norm_translate ha h hU, norm_inv, inv_pow, div_eq_inv_mul]
end GlobalTheory.OddThetaNorm
