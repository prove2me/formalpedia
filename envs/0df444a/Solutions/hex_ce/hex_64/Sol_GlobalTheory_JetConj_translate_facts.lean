-- Prove2me | solution 1 for GlobalTheory.JetConj.translate_facts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T03:40:02.947686+00:00
-- url     : https://prove2.me/submissions/1c9d9b0c-b474-478b-bce1-97f43465cff5

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_6c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdealPeriodLatticeOfCurveDatum
import Definitions.hex_ca.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeInvariantsPeriodPairDictionary
import Definitions.hex_4e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaFunctionExistenceUniqueness
import Definitions.hex_d6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutes
import Definitions.hex_29.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GalStarComplexMultiplicationPoints
import Definitions.hex_4e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaloisTaylorSeriesCanonicalOddThetaAllStatement
import Definitions.hex_f5.hex_81.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SecondDerivSigmaProductAtZero
import Definitions.hex_42.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaloisConjTaylorThetaTranslate
import Theorems.hex_8c.hex_cf.Thm_GlobalTheory_JetConj_exists_basis_of_periodPair
import Theorems.hex_81.hex_14.Thm_GlobalTheory_JetConj_isSigmaLike_sgStar
import Theorems.hex_cf.hex_55.Thm_GlobalTheory_JetConj_differentiable_U1
import Theorems.hex_bb.hex_e8.Thm_GlobalTheory_JetConj_thetaTranslate_canonicalOddTheta_of_half_mem
import Theorems.hex_03.hex_c7.Thm_GlobalTheory_JetConj_thetaTranslate_natCast_mul
import Theorems.hex_01.hex_9d.Thm_GlobalTheory_JetConj_thetaTranslate_zero_at_shifted_point
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_b7.hex_80.Thm_Formalism_MainNotions_GL3Theta_TwistedThetaTheorem_mono
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6d.hex_28.Thm_GlobalTheory_JetConj_eventually_add_notMem
import Theorems.hex_aa.hex_ba.Thm_GlobalTheory_OddTheta_sgStar_laws
import Theorems.hex_5b.hex_30.Thm_GlobalTheory_latticeIsogeny_latticePoint
import Theorems.hex_4d.hex_95.Thm_GlobalTheory_latticePointEquiv_mk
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.latticeIsogeny_latticePoint
attribute [local simp] GlobalTheory.latticePointEquiv_mk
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
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 Filter Topology PeriodPair
open GlobalTheory GlobalTheory.JetConj
variable {Λ : AddSubgroup ℂ} {L : PeriodPair}
namespace GlobalTheory.JetConj
theorem _root_.solution (h : ∀ z, z ∈ Λ ↔ z ∈ L.lattice) {u : ℂ} (hu : u ∉ Λ) {m k : ℕ}
    (hk : m ^ 2 = k + 1) (hN : ((m ^ 2 : ℕ) : ℂ) * u ∈ Λ) :
    ∃ K : ℂ → ℂ, AnalyticAt ℂ K 0 ∧ K 0 ≠ 0 ∧
      ((fun z => U1 Λ ((2 * m : ℕ) * u) (sgStar Λ) ((2 * m : ℕ) * z)) =ᶠ[𝓝 0]
        fun z => K z * divQuot (sgStar Λ) u (2 * m) z) ∧
      ((fun z => sgStar Λ ((2 * m ^ 2 : ℕ) * z)) =ᶠ[𝓝 0]
        fun z => K z ^ (m ^ 2) * divQuot (sgStar Λ) u (2 * m ^ 2) z) ∧
      K 0 = (0 - divQuot (sgStar Λ) u k 0) * (divQuot (sgStar Λ) u (k + 2) 0)⁻¹ := by
  have H := isSigmaLike_sgStar h
  obtain ⟨⟨-, -, hodd, hq⟩, -⟩ := GlobalTheory.OddTheta.sgStar_laws Λ (exists_basis_of_periodPair h)
  have hu' : 0 + u ∉ L.lattice := by simpa [← h] using hu
  have hev : ∀ᶠ z in 𝓝 0, sgStar Λ (z + u) ≠ 0 :=
    (eventually_add_notMem L hu').mono fun z hz => mt (H.zero_iff _).1 hz
  have h0 : sgStar Λ (0 + u) ≠ 0 := hev.self_of_nhds
  have hc : U1 Λ u (sgStar Λ) 0 ≠ 0 := mul_ne_zero h0 (Complex.exp_ne_zero _)
  refine ⟨fun z => U1 Λ u (sgStar Λ) z ^ ((2 * m) ^ 2),
    ((differentiable_U1 H.diff u).analyticAt 0).fun_pow _, pow_ne_zero _ hc, ?_, ?_, ?_⟩
  · filter_upwards [hev] with z hz using thetaTranslate_natCast_mul hz _
  · filter_upwards [hev] with z hz
    rw [← pow_mul, show (2 * m) ^ 2 * m ^ 2 = (2 * m ^ 2) ^ 2 by ring, ← thetaTranslate_natCast_mul hz,
      thetaTranslate_canonicalOddTheta_of_half_mem h]
    convert hN using 1
    push_cast
    ring
  · have e1 := thetaTranslate_natCast_mul (Λ := Λ) h0 (k + 2)
    have e2 := thetaTranslate_natCast_mul (Λ := Λ) h0 k
    have f1 := thetaTranslate_zero_at_shifted_point (Λ := Λ) (sgStar Λ) u (k + 1) 1 (by norm_num)
    have f2 := thetaTranslate_zero_at_shifted_point (Λ := Λ) (sgStar Λ) u (k + 1) (-1) (by norm_num)
    have hN' : ((k + 1 : ℝ) : ℂ) * u ∈ Λ := by
      rw [hk] at hN
      exact_mod_cast hN
    rw [hq _ hN'] at f1 f2
    rw [show ((k + 1 + 1 : ℝ) : ℂ) = ((k + 2 : ℕ) : ℂ) by push_cast; ring] at f1
    rw [show ((k + 1 + -1 : ℝ) : ℂ) = ((k : ℕ) : ℂ) by push_cast; ring] at f2
    rw [mul_zero] at e1 e2
    rw [e1, Complex.ofReal_one, one_mul u] at f1
    rw [e2, Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul u, hodd] at f2
    have hψ : divQuot (sgStar Λ) u (k + 2) 0 ≠ 0 := by
      intro e
      rw [e, mul_zero] at f1
      rw [zero_add] at h0
      refine mul_ne_zero (mul_ne_zero ?_ h0) (Complex.exp_ne_zero _) f1.symm
      split_ifs <;> norm_num
    rw [eq_mul_inv_iff_mul_eq₀ hψ]
    apply mul_left_cancel₀ (pow_ne_zero (k ^ 2) hc)
    rw [show (k + 2) ^ 2 = k ^ 2 + (2 * m) ^ 2 by nlinarith, pow_add] at f1
    linear_combination f1 + f2
end GlobalTheory.JetConj
