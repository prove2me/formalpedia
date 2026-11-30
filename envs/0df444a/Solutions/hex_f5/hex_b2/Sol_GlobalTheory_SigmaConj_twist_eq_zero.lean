-- Prove2me | solution 1 for GlobalTheory.SigmaConj.twist_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T04:18:45.848302+00:00
-- url     : https://prove2.me/submissions/214d120b-f2b5-49e9-86a4-2356ede438fd

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_11.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsMulEqPolynomialWeierstrassP
import Definitions.hex_d6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutes
import Definitions.hex_6c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdealPeriodLatticeOfCurveDatum
import Definitions.hex_ca.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeInvariantsPeriodPairDictionary
import Definitions.hex_4e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaFunctionExistenceUniqueness
import Definitions.hex_81.hex_61.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaloisTaylorSeriesCanonicalOddThetaAll
import Theorems.hex_8d.hex_3f.Thm_GlobalTheory_SigmaConj_eq_of_eq_off
import Theorems.hex_00.hex_ce.Thm_GlobalTheory_SigmaConj_exp_scale
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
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
open scoped BigOperators Topology
open Filter
noncomputable section
open GlobalTheory GlobalTheory.SigmaConj
variable (L : PeriodPair)
variable {L} {f : ℂ → ℂ} {k α : ℂ} {N : ℕ}
namespace GlobalTheory.SigmaConj
theorem _root_.solution (hf : Differentiable ℂ f) (h0 : ∀ z, f z = 0 ↔ z ∈ L.lattice)
    (hp : ∀ ω ∈ L.lattice, ∀ z, f (z + ω) ^ 2 =
      f z ^ 2 * Complex.exp (k * (2 * z + ω) * (starRingEnd ℂ) ω))
    (hα : α * (starRingEnd ℂ) α = N) (hα0 : α ≠ 0) (hαN : α ^ 2 ≠ N) {c : ℂ} {R : ℂ → ℂ}
    (h : ∀ z ∉ L.lattice, (f (α * z) * Complex.exp (c * (α * z) ^ 2)) ^ 2 =
      (f z * Complex.exp (c * z ^ 2)) ^ (2 * N) * R (L.weierstrassP z)) : c = 0 := by
  have hfc := hf.continuous
  set κ : ℂ := 2 * c * (α ^ 2 - N) with hκ
  have h1 : ∀ z ∉ L.lattice, f (α * z) ^ 2 * Complex.exp (κ * z ^ 2) =
      (f z ^ 2) ^ N * R (L.weierstrassP z) := fun z hz => by
    apply mul_right_cancel₀ (pow_ne_zero (2 * N) (Complex.exp_ne_zero (c * z ^ 2)))
    have e : Complex.exp (κ * z ^ 2) * Complex.exp (c * z ^ 2) ^ (2 * N) =
        Complex.exp (c * (α * z) ^ 2) ^ 2 := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1; rw [hκ]; push_cast; ring
    have := h z hz
    rw [mul_pow, ← e, mul_pow (f z)] at this
    rw [← pow_mul]
    linear_combination this
  have h2 : ∀ ω ∈ L.lattice, ∀ z, f (α * (z + ω)) ^ 2 * Complex.exp (κ * (z + ω) ^ 2) =
      f (α * z) ^ 2 * Complex.exp (κ * z ^ 2) *
        Complex.exp (k * (2 * z + ω) * (starRingEnd ℂ) ω) ^ N := fun ω hω =>
    eq_of_eq_off L (by fun_prop) (by fun_prop) fun z hz => by
      rw [h1 z hz, h1 _ (fun h => hz (by simpa using sub_mem h hω)), hp ω hω,
        L.weierstrassP_add_coe z ⟨ω, hω⟩]
      ring
  have hω := L.ω₁_mem_lattice
  have hω0 : L.ω₁ ≠ 0 := by simpa using L.indep.ne_zero 0
  generalize L.ω₁ = ω at hω hω0
  have h3 : α * ω ∈ L.lattice := by
    have := h2 ω hω 0
    simpa [(h0 0).2 (zero_mem _), h0] using this
  have h4 : ∀ w, Complex.exp (κ * (w / α + ω) ^ 2) = Complex.exp (κ * (w / α) ^ 2) :=
    eq_of_eq_off L (by fun_prop) (by fun_prop) fun w hw => by
      have e := h2 ω hω (w / α)
      rw [mul_add, hp _ h3, exp_scale hα, mul_div_cancel₀ _ hα0] at e
      apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 fun h => hw ((h0 w).1 h))
        (pow_ne_zero N (Complex.exp_ne_zero (k * (2 * (w / α) + ω) * (starRingEnd ℂ) ω))))
      linear_combination e
  by_contra hc
  have hκ0 : κ ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hc) (sub_ne_zero.2 hαN)
  have h5 := h4 (α * ((Real.pi * Complex.I / (κ * ω) - ω) / 2))
  rw [mul_div_cancel_left₀ _ hα0] at h5
  have e : κ * ((Real.pi * Complex.I / (κ * ω) - ω) / 2 + ω) ^ 2 =
      κ * ((Real.pi * Complex.I / (κ * ω) - ω) / 2) ^ 2 + Real.pi * Complex.I := by
    field_simp; ring
  rw [e, Complex.exp_add_pi_mul_I] at h5
  exact Complex.exp_ne_zero _ (CharZero.neg_eq_self_iff.1 h5)
end GlobalTheory.SigmaConj
