-- Prove2me | solution 1 for ShapleyNV.lemma_EC_2
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T23:22:05.980781+00:00
-- url     : https://prove2.me/submissions/a166f739-c7e3-4fb8-a9c1-c4c2638019e5

import Mathlib
import Definitions.hex_9e.hex_94.Def_ShapleyNV_shapley
import Definitions.hex_0f.hex_dd.Def_ShapleyNV_shapleyLower
import Theorems.hex_f9.hex_91.Thm_ShapleyNV_shapley_two_by_two

open MeasureTheory NNReal ENNReal

namespace ShapleyNV

theorem ec2_saddle (p q r s : ℝ) (h1 : ¬ max p s < min q r) (h2 : ¬ max q r < min p s) :
    min (max p q) (max r s) = max (min p r) (min q s) := by
  simp only [not_lt, min_le_iff, le_max_iff] at h1 h2
  simp only [max_def, min_def]
  split_ifs <;> rcases h1 with (h1 | h1) | (h1 | h1) <;> rcases h2 with (h2 | h2) | (h2 | h2) <;>
    linarith

theorem ec2_A_zero {X : Type*} [MetricSpace X] (D : Data X) (y : Fin D.K → ℝ) (x : X)
    (j : Fin D.K) (hj : dist x (D.xhat j) = 0) (k : Fin D.K) :
    shapleyA D y j k x = y j ∧ shapleyA D y k j x = y j := by
  by_cases hjk : j = k
  · subst hjk; simp [shapleyA]
  · have hx : x = D.xhat j := dist_eq_zero.mp hj
    have hk : 0 < dist x (D.xhat k) := by
      rw [hx]; exact dist_pos.mpr (D.xhat_inj.ne hjk)
    simp [shapleyA, hjk, Ne.symm hjk, hj, hk.ne']

theorem ec2_A_pos {X : Type*} [MetricSpace X] (D : Data X) (y : Fin D.K → ℝ) (x : X)
    (j k : Fin D.K) (hj : 0 < dist x (D.xhat j)) (hk : 0 < dist x (D.xhat k)) :
    (1 / dist x (D.xhat j) + 1 / dist x (D.xhat k)) * shapleyA D y j k x =
      y j / dist x (D.xhat j) + y k / dist x (D.xhat k) := by
  by_cases hjk : j = k
  · subst hjk; simp only [shapleyA, if_true]; ring
  · simp only [shapleyA, if_neg hjk]
    field_simp
    ring

theorem ec2_noDiag {X : Type*} [MetricSpace X] (D : Data X) (y : Fin D.K → ℝ) (x : X)
    (k i k' i' : Fin D.K) :
    ¬ max (shapleyA D y k i x) (shapleyA D y k' i' x) <
      min (shapleyA D y k i' x) (shapleyA D y k' i x) := by
  intro h
  rw [max_lt_iff, lt_min_iff, lt_min_iff] at h
  obtain ⟨⟨hab, hac⟩, hdb, hdc⟩ := h
  by_cases h0 : dist x (D.xhat k) = 0
  · have := (ec2_A_zero D y x k h0 i).1; have := (ec2_A_zero D y x k h0 i').1; linarith
  by_cases h1 : dist x (D.xhat i) = 0
  · have := (ec2_A_zero D y x i h1 k).2; have := (ec2_A_zero D y x i h1 k').2; linarith
  by_cases h2 : dist x (D.xhat k') = 0
  · have := (ec2_A_zero D y x k' h2 i).1; have := (ec2_A_zero D y x k' h2 i').1; linarith
  by_cases h3 : dist x (D.xhat i') = 0
  · have := (ec2_A_zero D y x i' h3 k).2; have := (ec2_A_zero D y x i' h3 k').2; linarith
  have p0 := lt_of_le_of_ne dist_nonneg (Ne.symm h0)
  have p1 := lt_of_le_of_ne dist_nonneg (Ne.symm h1)
  have p2 := lt_of_le_of_ne dist_nonneg (Ne.symm h2)
  have p3 := lt_of_le_of_ne dist_nonneg (Ne.symm h3)
  have e1 := ec2_A_pos D y x k i p0 p1
  have e2 := ec2_A_pos D y x k' i' p2 p3
  have e3 := ec2_A_pos D y x k i' p0 p3
  have e4 := ec2_A_pos D y x k' i p2 p1
  have t0 : 0 < 1 / dist x (D.xhat k) := by positivity
  have t1 : 0 < 1 / dist x (D.xhat i) := by positivity
  have t2 : 0 < 1 / dist x (D.xhat k') := by positivity
  have t3 : 0 < 1 / dist x (D.xhat i') := by positivity
  nlinarith [mul_pos t0 (sub_pos.2 hab), mul_pos t1 (sub_pos.2 hac),
    mul_pos t2 (sub_pos.2 hdc), mul_pos t3 (sub_pos.2 hdb)]

end ShapleyNV

open ShapleyNV in
theorem solution {X : Type*} [MetricSpace X] (D : Data X) (y : Fin D.K → ℝ) (hy : ∀ k, 0 ≤ y k) :
    ∀ x, shapley D y x = shapleyLower D y x := by
  intro x
  have : Nonempty (Fin D.K) := ⟨⟨0, D.K_pos⟩⟩
  exact ShapleyNV.shapley_two_by_two (fun i k => shapleyA D y k i x)
    (fun i i' k k' => ec2_saddle _ _ _ _ (ec2_noDiag D y x k i k' i') (ec2_noDiag D y x k i' k' i))
