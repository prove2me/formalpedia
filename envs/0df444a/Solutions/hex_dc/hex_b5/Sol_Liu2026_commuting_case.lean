-- Prove2me | solution 1 for Liu2026.commuting_case
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T22:46:55.28589+00:00
-- url     : https://prove2.me/submissions/6341ff5a-bc3c-4427-ade8-7f40ee55e2f9

import Definitions.hex_54.hex_9b.Def_Liu2026_Defs
set_option autoImplicit false
set_option autoImplicit false
namespace Liu2026
open Matrix
open scoped ComplexOrder

theorem commuting_case_arch (m n : ℕ) (x : Fin n → Fin m → ℝ) (hn : m + 2 ≤ n) :
    ∃ Q : Matrix (Fin n) (Fin 2) ℂ, IsFrame Q ∧
      ∀ j, ScalarOn Q (Matrix.diagonal (fun a => (x a j : ℂ))) := by
  classical
  have hdep : ¬ AffineIndependent ℝ x := by
    intro h
    have h1 := h.card_le_finrank_succ
    have h2 := Submodule.finrank_le (vectorSpan ℝ (Set.range x))
    rw [Module.finrank_fin_fun] at h2
    rw [Fintype.card_fin] at h1
    omega
  rw [affineIndependent_iff] at hdep
  push Not at hdep
  obtain ⟨s, w, hw0, hwx, a0, ha0s, ha0⟩ := hdep
  set I := s.filter (fun a => 0 ≤ w a) with hIdef
  set J := s.filter (fun a => ¬ 0 ≤ w a) with hJdef
  set SI := ∑ a ∈ I, w a with hSIdef
  have hIJ : SI + ∑ a ∈ J, w a = 0 := by
    rw [hSIdef, hIdef, hJdef, Finset.sum_filter_add_sum_filter_not]; exact hw0
  have hSI : 0 < SI := by
    obtain ⟨i, his, hi⟩ := Finset.exists_pos_of_sum_zero_of_exists_nonzero _ hw0 ⟨a0, ha0s, ha0⟩
    have hiI : i ∈ I := Finset.mem_filter.mpr ⟨his, hi.le⟩
    calc 0 < w i := hi
      _ ≤ SI := Finset.single_le_sum (fun a ha => (Finset.mem_filter.mp ha).2) hiI
  have hwxj : ∀ j, ∑ a ∈ I, w a * x a j + ∑ a ∈ J, w a * x a j = 0 := by
    intro j
    rw [hIdef, hJdef, Finset.sum_filter_add_sum_filter_not]
    have := congrFun hwx j
    simpa [Finset.sum_apply] using this
  let q0 : Fin n → ℝ := fun a => if a ∈ I then Real.sqrt (w a / SI) else 0
  let q1 : Fin n → ℝ := fun a => if a ∈ J then Real.sqrt (-w a / SI) else 0
  have hq00 : ∀ a, q0 a * q0 a = if a ∈ I then w a / SI else 0 := by
    intro a
    simp only [q0]
    split_ifs with h
    · exact Real.mul_self_sqrt (div_nonneg (Finset.mem_filter.mp h).2 hSI.le)
    · ring
  have hq11 : ∀ a, q1 a * q1 a = if a ∈ J then -w a / SI else 0 := by
    intro a
    simp only [q1]
    split_ifs with h
    · have hw : w a < 0 := lt_of_not_ge (Finset.mem_filter.mp h).2
      exact Real.mul_self_sqrt (div_nonneg (by linarith) hSI.le)
    · ring
  have hq01 : ∀ a, q0 a * q1 a = 0 := by
    intro a
    simp only [q0, q1]
    split_ifs with h1 h2
    · exact absurd (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    · ring
    · ring
    · ring
  have S00 : ∑ a, q0 a * q0 a = 1 := by
    simp_rw [hq00]
    rw [Finset.sum_ite_mem, Finset.univ_inter, ← Finset.sum_div, div_self hSI.ne']
  have S11 : ∑ a, q1 a * q1 a = 1 := by
    simp_rw [hq11]
    rw [Finset.sum_ite_mem, Finset.univ_inter, ← Finset.sum_div, Finset.sum_neg_distrib]
    rw [show -∑ a ∈ J, w a = SI by linarith, div_self hSI.ne']
  let c : Fin m → ℝ := fun j => (∑ a ∈ I, w a * x a j) / SI
  have T00 : ∀ j, ∑ a, q0 a * x a j * q0 a = c j := by
    intro j
    have e : ∀ a, q0 a * x a j * q0 a = x a j * (q0 a * q0 a) := fun a => by ring
    simp_rw [e, hq00, mul_ite, mul_zero]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
    simp only [c, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro a _
    ring
  have T11 : ∀ j, ∑ a, q1 a * x a j * q1 a = c j := by
    intro j
    have e : ∀ a, q1 a * x a j * q1 a = x a j * (q1 a * q1 a) := fun a => by ring
    simp_rw [e, hq11, mul_ite, mul_zero]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
    have h := hwxj j
    simp only [c]
    rw [eq_div_iff hSI.ne', Finset.sum_mul]
    have e2 : ∀ a ∈ J, x a j * (-w a / SI) * SI = -(w a * x a j) := by
      intro a _; field_simp
    rw [Finset.sum_congr rfl e2, Finset.sum_neg_distrib]
    linarith
  have T01 : ∀ j, ∑ a, q0 a * x a j * q1 a = 0 := by
    intro j
    apply Finset.sum_eq_zero
    intro a _
    have := hq01 a
    calc q0 a * x a j * q1 a = x a j * (q0 a * q1 a) := by ring
      _ = 0 := by rw [this, mul_zero]
  have T10 : ∀ j, ∑ a, q1 a * x a j * q0 a = 0 := by
    intro j
    rw [← T01 j]
    apply Finset.sum_congr rfl
    intro a _
    ring
  let qq : Fin 2 → Fin n → ℝ := ![q0, q1]
  let Q : Matrix (Fin n) (Fin 2) ℂ := Matrix.of fun a i => ((qq i a : ℝ) : ℂ)
  have entry1 : ∀ i k, (Qᴴ * Q) i k = ((∑ a, qq i a * qq k a : ℝ) : ℂ) := by
    intro i k
    simp [Q, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.conj_ofReal]
  have entry2 : ∀ (d : Fin n → ℝ) i k,
      (Qᴴ * Matrix.diagonal (fun a => (d a : ℂ)) * Q) i k =
        ((∑ a, qq i a * d a * qq k a : ℝ) : ℂ) := by
    intro d i k
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal]
    simp [Q, Matrix.conjTranspose_apply, Complex.conj_ofReal]
  refine ⟨Q, ?_, ?_⟩
  · unfold IsFrame
    ext i k
    rw [entry1]
    fin_cases i <;> fin_cases k
    · simp [qq, S00]
    · simp [qq, hq01]
    · simp [qq, hq01, mul_comm]
    · simp [qq, S11]
  · intro j
    refine ⟨c j, ?_⟩
    ext i k
    rw [entry2 (fun a => x a j)]
    fin_cases i <;> fin_cases k
    · simp [qq, T00]
    · simp [qq, T01]
    · simp [qq, T10]
    · simp [qq, T11]


end Liu2026

open Matrix

set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
open Liu2026 in
theorem solution (m n : ℕ) (x : Fin n → Fin m → ℝ) (hn : m + 2 ≤ n) :
    ∃ Q : Matrix (Fin n) (Fin 2) ℂ, IsFrame Q ∧
      ∀ j, ScalarOn Q (Matrix.diagonal (fun a => (x a j : ℂ))) := by
  apply Liu2026.commuting_case_arch <;> assumption
