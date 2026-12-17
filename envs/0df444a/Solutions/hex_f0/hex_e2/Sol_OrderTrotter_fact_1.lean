-- Prove2me | solution 1 for OrderTrotter.fact_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:30:19.460065+00:00
-- url     : https://prove2.me/submissions/e4841b23-8661-43db-a0bc-a98d6878f8a6

import Mathlib
import Definitions.hex_a4.hex_c8.Def_OrderTrotter_Coefficient

set_option autoImplicit false

open OrderTrotter

/-- The path matrices for `p = 2`, viewed as `4 × 4` matrices. -/
noncomputable def P4 (j : ℕ) : Matrix (Fin 4) (Fin 4) ℝ := pathMat 2 j

lemma exp_nil {k : ℕ} (x : Matrix (Fin k) (Fin k) ℝ) (m : ℕ) (hx : x ^ m = 0) :
    NormedSpace.exp x = ∑ n ∈ Finset.range m, ((n.factorial : ℝ)⁻¹) • x ^ n := by
  rw [congrFun (NormedSpace.exp_eq_tsum ℝ) x]
  apply tsum_eq_sum
  intro n hn
  simp only [Finset.mem_range, not_lt] at hn
  rw [show n = m + (n - m) by omega, pow_add, hx, zero_mul, smul_zero]

lemma P4_mul_self (j : ℕ) : P4 j * P4 j = 0 := by
  unfold P4 pathMat
  split_ifs with h
  · apply Matrix.single_mul_single_of_ne
    intro hne
    have := congrArg Fin.val hne
    simp at this
    omega
  · simp

lemma exp_gate4 (j : ℕ) (c : ℝ) :
    NormedSpace.exp (c • P4 j) = 1 + c • P4 j := by
  rw [exp_nil _ 2]
  · simp [Finset.sum_range_succ]
  · rw [smul_pow, pow_two (P4 j), P4_mul_self, smul_zero]

noncomputable def N4 : Matrix (Fin 4) (Fin 4) ℝ := !![0,1,0,0; 0,0,1,0; 0,0,0,1; 0,0,0,0]

lemma sumP4 : (∑ i ∈ Finset.Icc 1 3, P4 i) = N4 := by
  ext i j
  have : Finset.Icc 1 3 = {1, 2, 3} := by decide
  rw [this]
  fin_cases i <;> fin_cases j <;> simp [P4, pathMat, N4, Finset.sum_insert, Matrix.add_apply]

lemma N4_sq : N4 ^ 2 = !![0,0,1,0; 0,0,0,1; 0,0,0,0; 0,0,0,0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [N4, sq, Matrix.mul_apply, Fin.sum_univ_four]

lemma N4_cube : N4 ^ 3 = !![0,0,0,1; 0,0,0,0; 0,0,0,0; 0,0,0,0] := by
  rw [pow_succ, N4_sq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [N4, Matrix.mul_apply, Fin.sum_univ_four]

lemma N4_four : N4 ^ 4 = 0 := by
  rw [pow_succ, N4_cube]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [N4, Matrix.mul_apply, Fin.sum_univ_four]

lemma expN_entry : NormedSpace.exp (∑ i ∈ Finset.Icc 1 3, P4 i) 0 3 = 1 / 6 := by
  rw [sumP4, exp_nil N4 4 N4_four]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, N4_sq, N4_cube, Matrix.add_apply,
    Matrix.smul_apply, zero_add]
  simp [N4, Nat.factorial]

lemma fP2_eq (c' : Fin 2 → Bool) : fP 2 c' =
    ((suzukiList 2 (seqOfPattern (ofFin c') 2)).map
        (fun g => NormedSpace.exp (g.2 • P4 g.1))).prod 0 3 -
      NormedSpace.exp (∑ i ∈ Finset.Icc 1 3, P4 i) 0 3 := rfl

/-- The rational version of `P4`. -/
def Pq (j : ℕ) : Matrix (Fin 4) (Fin 4) ℚ :=
  if h : 1 ≤ j ∧ j ≤ 3 then Matrix.single ⟨j - 1, by omega⟩ ⟨j, by omega⟩ 1 else 0

/-- The rational gate `1 + ½ P_j`. -/
def Gq (j : ℕ) : Matrix (Fin 4) (Fin 4) ℚ := 1 + (1 / 2 : ℚ) • Pq j

lemma Gq_map (j : ℕ) :
    (Gq j).map (Rat.castHom ℝ) = NormedSpace.exp ((1 / 2 : ℝ) • P4 j) := by
  rw [exp_gate4]
  ext a b
  by_cases h : 1 ≤ j ∧ j ≤ 3
  · have h' : 1 ≤ j ∧ j ≤ 2 + 1 := h
    simp [Gq, Pq, P4, pathMat, h, h', Matrix.one_apply, Matrix.single_apply]
    split_ifs <;> norm_num
  · have h' : ¬ (1 ≤ j ∧ j ≤ 2 + 1) := h
    simp [Gq, Pq, P4, pathMat, h, h', Matrix.one_apply]
    split_ifs <;> norm_num

theorem solution (c' : Fin 2 → Bool) : fP 2 c' = -1 / 6 ∨ fP 2 c' = 1 / 12 := by
  obtain ⟨a, b, rfl⟩ : ∃ a b : Bool, c' = ![a, b] := ⟨c' 0, c' 1, by ext i; fin_cases i <;> rfl⟩
  rw [fP2_eq, expN_entry]
  cases a <;> cases b
  · have hl : suzukiList 2 (seqOfPattern (ofFin ![false, false]) 2) = [(3, 1 / 2), (2, 1 / 2), (1, 1 / 2), (1, 1 / 2), (2, 1 / 2), (3, 1 / 2)] := by
      simp [suzukiList, suzukiListAux, suzuki2List, seqOfPattern, ofFin]
    have hq : (Gq 3 * (Gq 2 * (Gq 1 * (Gq 1 * (Gq 2 * Gq 3))))) 0 3 = (1/4 : ℚ) := by decide +kernel
    rw [hl]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, ← Gq_map,
      ← Matrix.map_mul]
    rw [Matrix.map_apply, hq]
    right
    norm_num
  · have hl : suzukiList 2 (seqOfPattern (ofFin ![false, true]) 2) = [(2, 1 / 2), (1, 1 / 2), (3, 1 / 2), (3, 1 / 2), (1, 1 / 2), (2, 1 / 2)] := by
      simp [suzukiList, suzukiListAux, suzuki2List, seqOfPattern, ofFin]
    have hq : (Gq 2 * (Gq 1 * (Gq 3 * (Gq 3 * (Gq 1 * Gq 2))))) 0 3 = (0 : ℚ) := by decide +kernel
    rw [hl]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, ← Gq_map,
      ← Matrix.map_mul]
    rw [Matrix.map_apply, hq]
    left
    norm_num
  · have hl : suzukiList 2 (seqOfPattern (ofFin ![true, false]) 2) = [(3, 1 / 2), (1, 1 / 2), (2, 1 / 2), (2, 1 / 2), (1, 1 / 2), (3, 1 / 2)] := by
      simp [suzukiList, suzukiListAux, suzuki2List, seqOfPattern, ofFin]
    have hq : (Gq 3 * (Gq 1 * (Gq 2 * (Gq 2 * (Gq 1 * Gq 3))))) 0 3 = (1/4 : ℚ) := by decide +kernel
    rw [hl]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, ← Gq_map,
      ← Matrix.map_mul]
    rw [Matrix.map_apply, hq]
    right
    norm_num
  · have hl : suzukiList 2 (seqOfPattern (ofFin ![true, true]) 2) = [(1, 1 / 2), (2, 1 / 2), (3, 1 / 2), (3, 1 / 2), (2, 1 / 2), (1, 1 / 2)] := by
      simp [suzukiList, suzukiListAux, suzuki2List, seqOfPattern, ofFin]
    have hq : (Gq 1 * (Gq 2 * (Gq 3 * (Gq 3 * (Gq 2 * Gq 1))))) 0 3 = (1/4 : ℚ) := by decide +kernel
    rw [hl]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, ← Gq_map,
      ← Matrix.map_mul]
    rw [Matrix.map_apply, hq]
    right
    norm_num
