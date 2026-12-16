-- Prove2me | solution 1 for GraphTensorCP.lemma_2_28
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-16T02:55:40.604243+00:00
-- url     : https://prove2.me/submissions/61085cfc-8974-44f4-b218-91ef7f5f583c

import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Definitions.hex_70.hex_e3.Def_GraphTensorCP_IsDimMatrix
import Definitions.hex_8a.hex_f8.Def_GraphTensorCP_wt
import Definitions.hex_e5.hex_3d.Def_GraphTensorCP_specWeight
import Definitions.hex_30.hex_20.Def_mme_tensor_rank
import Theorems.hex_1a.hex_30.Thm_GraphTensorCP_theorem_2_20
import Theorems.hex_2d.hex_60.Thm_GraphTensorCP_lemma_2_25

universe u
open GraphTensorCP

private noncomputable def evalW {K : Type u} [Field K] {n : ℕ} {hn : 1 < n}
    (W : Matrix (Fin n) (Fin n) ℝ) (φ : Spec K n hn) : ℝ :=
  ∑ i, ∑ j, if i < j then W i j * specWeight φ i j else 0

private lemma evalW_add {K : Type u} [Field K] {n : ℕ} {hn : 1 < n}
    (W W' : Matrix (Fin n) (Fin n) ℝ) (φ : Spec K n hn) :
    evalW (W + W') φ = evalW W φ + evalW W' φ := by
  simp only [evalW, Matrix.add_apply, add_mul]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring

private lemma evalW_smul {K : Type u} [Field K] {n : ℕ} {hn : 1 < n}
    (c : ℝ) (W : Matrix (Fin n) (Fin n) ℝ) (φ : Spec K n hn) :
    evalW (c • W) φ = c * evalW W φ := by
  simp only [evalW, Matrix.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

private lemma evalW_bddAbove {K : Type u} [Field K] {n : ℕ} (hn : 1 < n)
    (W : Matrix (Fin n) (Fin n) ℝ) :
    BddAbove (Set.range (evalW (K := K) (hn := hn) W)) := by
  refine ⟨∑ i, ∑ j, if i < j then |W i j| else 0, ?_⟩
  rintro _ ⟨φ, rfl⟩
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  split_ifs with hij
  · obtain ⟨h0, h1⟩ := (GraphTensorCP.lemma_2_25 hn φ).1 i j hij
    calc W i j * specWeight φ i j ≤ |W i j| * specWeight φ i j :=
          mul_le_mul_of_nonneg_right (le_abs_self _) h0
      _ ≤ |W i j| * 1 := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ = |W i j| := mul_one _
  · exact le_rfl

theorem solution {K : Type u} [Field K] {n : ℕ} (hn : 1 < n) :
    (∀ Q : Matrix (Fin n) (Fin n) ℕ, IsDimMatrix Q →
      gammaF K hn (logWeight Q) = Real.logb 2 (MME.tensorAsymptoticRank (wt K Q))) ∧
    (∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      gammaF K hn (G.adjMatrix ℝ) =
        Real.logb 2 (MME.tensorAsymptoticRank (wt K (graphDim G 2)))) ∧
    (∀ W W' : Matrix (Fin n) (Fin n) ℝ, IsWeightMatrix W → IsWeightMatrix W' →
      (∀ i j, W i j ≤ W' i j) → gammaF K hn W ≤ gammaF K hn W') ∧
    ConvexOn ℝ {W : Matrix (Fin n) (Fin n) ℝ | IsWeightMatrix W} (gammaF K hn) ∧
    (∀ W : Matrix (Fin n) (Fin n) ℝ, IsWeightMatrix W → ∀ c : ℝ, 0 ≤ c →
      gammaF K hn (c • W) = c * gammaF K hn W) ∧
    (∀ W W' : Matrix (Fin n) (Fin n) ℝ, IsWeightMatrix W → IsWeightMatrix W' →
      gammaF K hn (W + W') ≤ gammaF K hn W + gammaF K hn W') ∧
    (∀ W W' : Matrix (Fin n) (Fin n) ℝ, IsWeightMatrix W → IsWeightMatrix W' →
      |gammaF K hn W - gammaF K hn W'| ≤ ∑ i, ∑ j, if i < j then |W i j - W' i j| else 0) := by
  have hne : Nonempty (Spec K n hn) := by
    obtain ⟨⟨φ, _⟩, _⟩ := (GraphTensorCP.theorem_2_20 (K := K) hn).1 MME.TensorObj.oneObj
    exact ⟨φ⟩
  have h1 : ∀ Q : Matrix (Fin n) (Fin n) ℕ, IsDimMatrix Q →
      gammaF K hn (logWeight Q) = Real.logb 2 (MME.tensorAsymptoticRank (wt K Q)) := by
    intro Q hQ
    obtain ⟨⟨φ_r, hφ_r⟩, hmax_r⟩ := (GraphTensorCP.theorem_2_20 (K := K) hn).1 (wt K Q)
    dsimp only at hφ_r
    refine le_antisymm ?_ ?_
    · refine ciSup_le fun φ => ?_
      have hle : (2 : ℝ) ^ evalW (logWeight Q) φ ≤ MME.tensorAsymptoticRank (wt K Q) := by
        dsimp only [evalW]
        rw [← ((GraphTensorCP.lemma_2_25 hn φ).2.2.1 Q hQ).2]
        exact hmax_r ⟨φ, rfl⟩
      calc evalW (logWeight Q) φ
          = Real.logb 2 ((2 : ℝ) ^ evalW (logWeight Q) φ) :=
            (Real.logb_rpow zero_lt_two (by norm_num)).symm
        _ ≤ Real.logb 2 (MME.tensorAsymptoticRank (wt K Q)) :=
            Real.logb_le_logb_of_le one_lt_two (Real.rpow_pos_of_pos zero_lt_two _) hle
    · have hval := ((GraphTensorCP.lemma_2_25 hn φ_r).2.2.1 Q hQ).2
      rw [hφ_r] at hval
      rw [hval, Real.logb_rpow zero_lt_two (by norm_num)]
      exact le_ciSup (evalW_bddAbove hn (logWeight Q)) φ_r
  have h2 : ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      gammaF K hn (G.adjMatrix ℝ) =
        Real.logb 2 (MME.tensorAsymptoticRank (wt K (graphDim G 2))) := by
    intro G _
    have hdim : IsDimMatrix (graphDim G 2) :=
      ⟨by ext i j; simp [graphDim, G.adj_comm],
       fun i j => by dsimp [graphDim]; split_ifs <;> omega,
       fun i => by simp [graphDim]⟩
    have hadj : G.adjMatrix ℝ = logWeight (graphDim G 2) := by
      ext i j
      dsimp [SimpleGraph.adjMatrix, logWeight, graphDim]
      split_ifs <;> simp
    rw [hadj, h1 (graphDim G 2) hdim]
  have h3 : ∀ W W' : Matrix (Fin n) (Fin n) ℝ, IsWeightMatrix W → IsWeightMatrix W' →
      (∀ i j, W i j ≤ W' i j) → gammaF K hn W ≤ gammaF K hn W' := by
    intro W W' _ _ hle
    refine ciSup_le fun φ => le_trans (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_)
      (le_ciSup (evalW_bddAbove hn W') φ)
    split_ifs with hij
    · exact mul_le_mul_of_nonneg_right (hle i j) ((GraphTensorCP.lemma_2_25 hn φ).1 i j hij).1
    · exact le_rfl
  have h4 : ConvexOn ℝ {W : Matrix (Fin n) (Fin n) ℝ | IsWeightMatrix W} (gammaF K hn) := by
    refine ⟨fun W hW W' hW' a b ha hb _ => ⟨?_, ?_, ?_⟩, fun W _ W' _ a b ha hb _ => ?_⟩
    · ext i j
      simp [Matrix.add_apply, Matrix.smul_apply, hW.1.apply i j, hW'.1.apply i j]
    · intro i
      simp [hW.2.1 i, hW'.2.1 i]
    · intro i j
      exact add_nonneg (mul_nonneg ha (hW.2.2 i j)) (mul_nonneg hb (hW'.2.2 i j))
    · refine ciSup_le fun φ => ?_
      change evalW (a • W + b • W') φ ≤ _
      rw [evalW_add, evalW_smul, evalW_smul]
      exact add_le_add
        (mul_le_mul_of_nonneg_left (le_ciSup (evalW_bddAbove hn W) φ) ha)
        (mul_le_mul_of_nonneg_left (le_ciSup (evalW_bddAbove hn W') φ) hb)
  have h5 : ∀ W : Matrix (Fin n) (Fin n) ℝ, IsWeightMatrix W → ∀ c : ℝ, 0 ≤ c →
      gammaF K hn (c • W) = c * gammaF K hn W := by
    intro W _ c hc
    rcases eq_or_lt_of_le hc with rfl | hc_pos
    · rw [zero_smul, zero_mul]
      change (⨆ φ : Spec K n hn, evalW 0 φ) = 0
      have hz : ∀ φ : Spec K n hn, evalW (K := K) (hn := hn) 0 φ = 0 := fun φ => by
        simp [evalW]
      simp_rw [hz]
      exact ciSup_const
    · refine le_antisymm ?_ ?_
      · refine ciSup_le fun φ => ?_
        change evalW (c • W) φ ≤ _
        rw [evalW_smul]
        exact mul_le_mul_of_nonneg_left (le_ciSup (evalW_bddAbove hn W) φ) hc
      · rw [← le_div_iff₀' hc_pos]
        refine ciSup_le fun φ => (le_div_iff₀' hc_pos).mpr ?_
        change c * evalW W φ ≤ _
        rw [← evalW_smul]
        exact le_ciSup (evalW_bddAbove hn (c • W)) φ
  have h6 : ∀ W W' : Matrix (Fin n) (Fin n) ℝ, IsWeightMatrix W → IsWeightMatrix W' →
      gammaF K hn (W + W') ≤ gammaF K hn W + gammaF K hn W' := by
    intro W W' _ _
    refine ciSup_le fun φ => ?_
    change evalW (W + W') φ ≤ _
    rw [evalW_add]
    exact add_le_add (le_ciSup (evalW_bddAbove hn W) φ) (le_ciSup (evalW_bddAbove hn W') φ)
  have hbound : ∀ A B : Matrix (Fin n) (Fin n) ℝ,
      gammaF K hn A - gammaF K hn B ≤ ∑ i, ∑ j, if i < j then |A i j - B i j| else 0 := by
    intro A B
    rw [sub_le_iff_le_add]
    refine ciSup_le fun φ => ?_
    have hdiff : evalW A φ - evalW B φ ≤ ∑ i, ∑ j, if i < j then |A i j - B i j| else 0 := by
      simp only [evalW]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      split_ifs with hij
      · obtain ⟨h0, h1⟩ := (GraphTensorCP.lemma_2_25 hn φ).1 i j hij
        rw [← sub_mul]
        calc (A i j - B i j) * specWeight φ i j
            ≤ |A i j - B i j| * specWeight φ i j :=
              mul_le_mul_of_nonneg_right (le_abs_self _) h0
          _ ≤ |A i j - B i j| * 1 := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
          _ = |A i j - B i j| := mul_one _
      · simp
    have hB : evalW B φ ≤ gammaF K hn B := le_ciSup (evalW_bddAbove hn B) φ
    change evalW A φ ≤ _
    linarith
  refine ⟨h1, h2, h3, h4, h5, h6, fun W W' _ _ => ?_⟩
  refine abs_sub_le_iff.mpr ⟨hbound W W', (hbound W' W).trans_eq ?_⟩
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp [abs_sub_comm]
