-- Prove2me | solution 1 for GlobalTheory.Dec.FormF.trace_transpose_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T00:27:41.750875+00:00
-- url     : https://prove2.me/submissions/29dcae57-942c-4ab3-9105-284fe9ad07b2

import Mathlib
import Definitions.hex_5f.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ScalarOfMultOne
import Definitions.hex_b5.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmoothAddSmul
import Definitions.hex_ac.hex_16.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CommuteGelfandInvariantMatrixUnitsOfGlRel
import Definitions.hex_0e.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TraceTransposePow
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_04.hex_1f.Thm_Formalism_REAL_epowCov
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


section
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec
open scoped InnerProductSpace ComplexOrder
noncomputable section
namespace GlobalTheory.Dec.FormF
private lemma matrix_of_pow_apply_eq_epow {n : ℕ} {A : Type} [Ring A] (E : Fin n → Fin n → A) (k : ℕ) (a b : Fin n) :
    (Matrix.of E ^ k) a b = Formalism.REAL.epow E k a b := by
  induction k generalizing b with
  | zero => simp [Formalism.REAL.epow, Matrix.one_apply]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    simp only [ih, Matrix.of_apply, Formalism.REAL.epow]
private lemma matrix_of_pow_succ_apply_sub_nsmul_add_trace {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    (E : Fin n → Fin n → Module.End ℂ V) (hE : Formalism.REAL.GlRel E) (j : ℕ) (a b : Fin n) :
    ∑ c, E c a * (Matrix.of E ^ j) b c =
      (Matrix.of E ^ (j + 1)) b a - n • (Matrix.of E ^ j) b a +
        if a = b then ∑ c, (Matrix.of E ^ j) c c else 0 := by
  simp only [matrix_of_pow_apply_eq_epow]
  have h1 : ∀ c, E c a * Formalism.REAL.epow E j b c = Formalism.REAL.epow E j b c * E c a +
      ((if a = b then Formalism.REAL.epow E j c c else 0) - Formalism.REAL.epow E j b a) := by
    intro c
    have := Formalism.REAL.epowCov (Module.End ℂ V) n E hE j b c c a
    rw [if_pos rfl] at this
    rw [← this]
    abel
  rw [Finset.sum_congr rfl fun c _ => h1 c]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [show Formalism.REAL.epow E (j + 1) b a = ∑ c, Formalism.REAL.epow E j b c * E c a from rfl]
  by_cases hab : a = b
  · simp only [hab, if_true]
    abel
  · simp only [hab, if_false, Finset.sum_const_zero]
    abel
private lemma ite_eq_trace_matrix_of_pow_apply {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    (E : Fin n → Fin n → Module.End ℂ V) (hE : Formalism.REAL.GlRel E) (j : ℕ) (a b : Fin n) (w : V) :
    ∑ c, E c a ((Matrix.of E ^ j) b c w) = (Matrix.of E ^ (j + 1)) b a w - n • (Matrix.of E ^ j) b a w +
      if a = b then (∑ c, (Matrix.of E ^ j) c c) w else 0 := by
  have := congrArg (fun T : Module.End ℂ V => T w) (matrix_of_pow_succ_apply_sub_nsmul_add_trace E hE j a b)
  simp only [LinearMap.sum_apply, Module.End.mul_apply] at this
  rw [this]
  split_ifs <;> simp
private lemma sum_range_shift_smul_eq_sub_add {Y : Type} [AddCommGroup Y] [Module ℂ Y] (α : ℕ → ℂ) (m : ℕ) (N φ : ℂ)
    (y : ℕ → Y) :
    ∑ j ∈ Finset.range (m + 2), ((if 1 ≤ j then α (j - 1) else 0) - N * (if j ≤ m then α j else 0) +
        (if j = 0 then φ else 0)) • y j =
      ∑ j ∈ Finset.range (m + 1), α j • y (j + 1) - N • ∑ j ∈ Finset.range (m + 1), α j • y j + φ • y 0 := by
  simp only [add_smul, sub_smul, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_smul, ← Finset.smul_sum]
  have h1 : ∑ j ∈ Finset.range (m + 2), (if 1 ≤ j then α (j - 1) else 0) • y j =
      ∑ j ∈ Finset.range (m + 1), α j • y (j + 1) := by
    rw [Finset.sum_range_succ']
    simp
  have h2 : ∑ j ∈ Finset.range (m + 2), (if j ≤ m then α j else 0) • y j =
      ∑ j ∈ Finset.range (m + 1), α j • y j := by
    rw [Finset.sum_range_succ]
    simp only [show ¬ (m + 1 ≤ m) from by omega, if_false, zero_smul, add_zero]
    exact Finset.sum_congr rfl fun j hj => by
      rw [if_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
  have h3 : ∑ j ∈ Finset.range (m + 2), (if j = 0 then φ else 0) • y j = φ • y 0 := by
    rw [Finset.sum_range_succ']
    simp
  rw [h1, h2, h3]
private lemma sum_mulVec_one_eq_sum_entries {n : ℕ} (P : Matrix (Fin n) (Fin n) ℂ) :
    ∑ i, (P *ᵥ fun _ => (1 : ℂ)) i = ∑ a, ∑ b, P a b := by
  simp [Matrix.mulVec, dotProduct]
variable {n : ℕ}
end GlobalTheory.Dec.FormF
end
end

set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec
open scoped InnerProductSpace ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.Dec GlobalTheory.Dec.FormF
open Polynomial
namespace GlobalTheory.Dec.FormF
theorem _root_.solution {V : Type} [AddCommGroup V] [Module ℂ V] {n : ℕ} (E : Fin n → Fin n → Module.End ℂ V)
    (hE : Formalism.REAL.GlRel E) (χ : Fin n → ℂ) (v : V)
    (hv : ∀ k : ℕ, (∑ c, (Matrix.of E ^ k) c c) v = gelfVal χ k • v) (m : ℕ) :
    (∑ c, (Matrix.of (fun a b => E b a) ^ m) c c) v = ((-1) ^ m * gelfVal (fun a => -χ a) m) • v := by
  set Am := Formalism.REAL.Amat (fun c => χ c + ((n : ℂ) - 1) / 2) with hAm
  set M : Matrix (Fin n) (Fin n) ℂ := Am - (n : ℂ) • 1 + Matrix.of (fun _ _ => (1 : ℂ)) with hM
  have hgv : ∀ k, gelfVal χ k = ∑ a, ∑ b, (Am ^ k) a b := fun k => rfl
  have hsumvec : ∀ (m : ℕ) (α : ℕ → ℂ), ∑ i, ((∑ j ∈ Finset.range (m + 1), α j • Am ^ j) *ᵥ fun _ => (1 : ℂ)) i =
      ∑ j ∈ Finset.range (m + 1), α j * gelfVal χ j := by
    intro m α
    rw [sum_mulVec_one_eq_sum_entries]
    have hab : ∀ a b, (∑ j ∈ Finset.range (m + 1), α j • Am ^ j) a b =
        ∑ j ∈ Finset.range (m + 1), α j * (Am ^ j) a b := by
      intro a b
      simp [Matrix.sum_apply]
    simp only [hab, hgv, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
  have key : ∀ m : ℕ, ∃ α : ℕ → ℂ,
      (∀ a b, (Matrix.of (fun a b => E b a) ^ m) a b v =
        ∑ j ∈ Finset.range (m + 1), α j • (Matrix.of E ^ j) b a v) ∧
      (∑ j ∈ Finset.range (m + 1), α j • Am ^ j) *ᵥ (fun _ => (1 : ℂ)) = M ^ m *ᵥ (fun _ => 1) := by
    intro m
    induction m with
    | zero =>
      refine ⟨fun _ => 1, fun a b => ?_, ?_⟩
      · by_cases hab : a = b
        · subst hab
          simp
        · simp [Matrix.one_apply, hab, Ne.symm hab]
      · simp
    | succ m ih =>
      obtain ⟨α, h1, h2⟩ := ih
      set φ : ℂ := ∑ j ∈ Finset.range (m + 1), α j * gelfVal χ j with hφ
      refine ⟨fun j => (if 1 ≤ j then α (j - 1) else 0) - (n : ℂ) * (if j ≤ m then α j else 0) +
        (if j = 0 then φ else 0), fun a b => ?_, ?_⟩
      · rw [sum_range_shift_smul_eq_sub_add α m (n : ℂ) φ (fun j => (Matrix.of E ^ j) b a v)]
        rw [pow_succ', Matrix.mul_apply, LinearMap.sum_apply]
        simp only [Module.End.mul_apply, Matrix.of_apply, h1, map_sum, map_smul]
        rw [Finset.sum_comm]
        simp only [← Finset.smul_sum]
        simp only [ite_eq_trace_matrix_of_pow_apply E hE, hv]
        simp only [smul_add, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
        congr 1
        · congr 1
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [smul_comm, Nat.cast_smul_eq_nsmul]
        · by_cases hab : a = b
          · subst hab
            simp [hφ, Finset.sum_smul, smul_smul]
          · simp [hab, Ne.symm hab, Matrix.one_apply_ne (Ne.symm hab)]
      · rw [sum_range_shift_smul_eq_sub_add α m (n : ℂ) φ (fun j => Am ^ j), pow_succ', ← Matrix.mulVec_mulVec, ← h2,
          Matrix.mulVec_mulVec]
        have hP : ∑ j ∈ Finset.range (m + 1), α j • Am ^ (j + 1) = Am * ∑ j ∈ Finset.range (m + 1), α j • Am ^ j := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by rw [Matrix.mul_smul, pow_succ']
        rw [hP, pow_zero, hM, Matrix.add_mul, Matrix.sub_mul, Matrix.add_mulVec, Matrix.sub_mulVec,
          Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mul, Matrix.one_mul]
        congr 1
        rw [← Matrix.mulVec_mulVec]
        ext i
        have := hsumvec m α
        simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, one_mul, Matrix.smul_apply, Matrix.one_apply,
          smul_eq_mul, mul_one] at this ⊢
        rw [this, hφ]
        simp
  obtain ⟨α, h1, h2⟩ := key m
  have hM' : M = (-Formalism.REAL.Amat (fun c => -χ c + ((n : ℂ) - 1) / 2))ᵀ := by
    ext a b
    simp only [hM, hAm, Formalism.REAL.Amat, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.of_apply, Matrix.transpose_apply, Matrix.neg_apply, smul_eq_mul]
    rcases lt_trichotomy a b with h | rfl | h
    · simp [h, h.ne, h.ne', not_lt.2 h.le]
    · simp
      ring
    · simp [h, h.ne, h.ne', not_lt.2 h.le]
  have hval : ∑ j ∈ Finset.range (m + 1), α j * gelfVal χ j = (-1) ^ m * gelfVal (fun a => -χ a) m := by
    rw [← hsumvec m α, h2, sum_mulVec_one_eq_sum_entries, hM', ← Matrix.transpose_pow]
    have hneg : (-Formalism.REAL.Amat (fun c => -χ c + ((n : ℂ) - 1) / 2)) ^ m =
        ((-1 : ℂ) ^ m) • Formalism.REAL.Amat (fun c => -χ c + ((n : ℂ) - 1) / 2) ^ m := by
      rw [← _root_.smul_pow, neg_one_smul]
    rw [hneg]
    simp only [Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul, gelfVal, Finset.mul_sum]
    exact Finset.sum_comm
  rw [LinearMap.sum_apply]
  simp only [h1]
  rw [Finset.sum_comm]
  simp only [← Finset.smul_sum, ← LinearMap.sum_apply, hv, smul_smul, ← Finset.sum_smul]
  rw [hval]
end GlobalTheory.Dec.FormF
