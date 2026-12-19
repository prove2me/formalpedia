-- Prove2me | solution 1 for DynThreshRD.sparse_zero_target
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T00:11:19.985992+00:00
-- url     : https://prove2.me/submissions/9c2aff79-0e57-4af6-afff-318d0509ed3a

import Theorems.hex_47.hex_c4.Thm_DynThreshRD_sparse_moment_bounds
open DynThreshRD DynThreshRD.SparseDesign MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
noncomputable section

private lemma weighted (t : ℕ) (s : PHist t) (z : ℝ) :
    Q model ⊤ (1/2) 0 .Y t s z true * density t s z =
    Q model ⊤ (1/2) 0 .Y t s z false * density t s z := by
  cases t with
  | zero => simp [density]
  | succ t =>
    rw [((sparse_moment_bounds.1 _ s _ true).1 .Y).1,
      ((sparse_moment_bounds.1 _ s _ false).1 .Y).1,
      (sparse_moment_bounds.2.1 t s true).1,(sparse_moment_bounds.2.1 t s false).1]

theorem solution :
    ratio9 model ⊤ (1/2) 0 density = 0 ∧
    ∀ (K : ℝ → ℝ) (h : ℝ), biasRD model ⊤ (1/2) 0 density K h = 0 := by
  have hg : gradSum model ⊤ (1/2) 0 density .Y = 0 := by
    unfold gradSum
    have hz (t : ℕ) (ω : ℕ → Obs) :
        dQ model ⊤ (1/2) 0 .Y t (St ω t) * density t (St ω t) 0 = 0 := by
      unfold dQ
      rw [sub_mul]
      simpa only [EReal.coe_zero] using sub_eq_zero.mpr (weighted t (St ω t) 0)
    simp only [dsum,hz,integral_zero,mul_zero,ite_self,tsum_zero]
  have hr : ratio9 model ⊤ (1/2) 0 density = 0 := by rw [ratio9,hg,zero_div]
  have he : muRa model ⊤ (1/2) 0 density .Y true = muRa model ⊤ (1/2) 0 density .Y false := by
    funext z
    simp only [muRa,weighted]
  exact ⟨hr,fun K h => by simp only [biasRD,dmu2,he,hr,sub_self,zero_mul,sub_zero,mul_zero,zero_div]⟩
