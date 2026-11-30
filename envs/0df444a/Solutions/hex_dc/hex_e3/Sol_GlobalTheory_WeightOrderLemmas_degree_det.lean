-- Prove2me | solution 1 for GlobalTheory.WeightOrderLemmas.degree_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T06:24:08.218133+00:00
-- url     : https://prove2.me/submissions/57ad8073-02e1-4d01-85e4-ac350413abff

import Definitions.hex_6f.hex_95.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_LetAct
import Definitions.hex_05.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_WeightVariableFormula
import Theorems.hex_43.hex_f3.Thm_GlobalTheory_WeightOrderLemmas_degree_sum_monomial
import Theorems.hex_d6.hex_33.Thm_GlobalTheory_WeightOrderLemmas_weight_variable_formula
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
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
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.WeightOrderLemmas
open MvPolynomial
open scoped MonomialOrder
open GlobalTheory.FrameRead
variable {Ix : Type} [Fintype Ix] [DecidableEq Ix] {p q n : ℕ} (h : p + q ≤ n) {K : Type} [Field K]
namespace GlobalTheory.WeightOrderLemmas
theorem _root_.solution (m : MonomialOrder.{0,0} (Lt Ix p q n))
    (hm : ∀ c d : Lt Ix p q n →₀ ℕ, Finsupp.weight wt c < Finsupp.weight wt d → c ≺[m] d) (t : Ix) :
    (xm p q n K t).det ≠ 0 ∧ m.degree (xm p q n K t).det =
      ∑ k : Fin n, if hk : (k : ℕ) < p then Finsupp.single ((t, Sum.inl ⟨k, hk⟩), k) 1 else 0 := by
  let e : Equiv.Perm (Fin n) → Lt Ix p q n →₀ ℕ := fun σ =>
    ∑ k : Fin n, if hk : (k : ℕ) < p then Finsupp.single ((t, Sum.inl ⟨k, hk⟩), σ k) 1 else 0
  let c : Equiv.Perm (Fin n) → K := fun σ =>
    (Equiv.Perm.sign σ : ℤ) * ∏ k : Fin n, if (k : ℕ) < p then 1 else if σ k = k then 1 else 0
  have h1 : (xm p q n K t).det = ∑ σ, monomial (e σ) (c σ) := by
    rw [Matrix.det_apply']
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [monomial_sum_index, map_mul, map_prod, mul_assoc, ← Finset.prod_mul_distrib, map_intCast]
    congr 1
    refine Finset.prod_congr rfl fun k _ => ?_
    simp only [xm, Matrix.of_apply]
    split_ifs <;> simp [X]
  rw [h1]
  refine degree_sum_monomial m wt hm e c 1 (by simp [c]) fun σ hσ hc => ?_
  have h2 : ∀ k : Fin n, ¬ (k : ℕ) < p → σ k = k := by
    intro k hk
    have := Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hc) k (Finset.mem_univ _)
    by_contra h3
    simp [hk, h3] at this
  simp only [e, map_sum]
  apply Finset.sum_lt_sum
  · intro k _
    split_ifs
    · simp only [Finsupp.weight_single, one_smul]
      zify
      simp only [weight_variable_formula, Equiv.Perm.coe_one, id]
      nlinarith [sq_nonneg (((σ k : ℕ) : ℤ) - (k : ℕ))]
    · rfl
  · obtain ⟨k, hk⟩ : ∃ k, σ k ≠ k := by
      by_contra h3
      push Not at h3
      exact hσ (Equiv.ext h3)
    have hk' : (k : ℕ) < p := by by_contra h3; exact hk (h2 k h3)
    refine ⟨k, Finset.mem_univ _, ?_⟩
    simp only [hk', dif_pos, Finsupp.weight_single, one_smul]
    zify
    simp only [weight_variable_formula, Equiv.Perm.coe_one, id]
    have : ((σ k : ℕ) : ℤ) - (k : ℕ) ≠ 0 := by
      intro e; apply hk; simp only [Fin.ext_iff]; omega
    nlinarith [sq_pos_of_ne_zero this]
end GlobalTheory.WeightOrderLemmas
