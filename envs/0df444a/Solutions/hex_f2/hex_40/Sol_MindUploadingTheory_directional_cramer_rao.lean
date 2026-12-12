-- Prove2me | solution 1 for MindUploadingTheory.directional_cramer_rao
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T19:18:44.465335+00:00
-- url     : https://prove2.me/submissions/3201d36f-6ddf-40ce-9bae-7a5c1617becd

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Definitions.hex_30.hex_fd.Def_MUT_FisherGeometry
open scoped BigOperators

open MindUploadingTheory LeanPool.CencovPetz

theorem solution {X : Type} [Fintype X]
    (p : Simplex X) (v : tangentSpace X) (T : X → ℝ) :
    (∑ x, T x * ((v : X → ℝ) x))^2 ≤ finiteVariance p.p T * fisherBilin p v v := by
  have hz : ∑ x, (v : X → ℝ) x = 0 := v.property
  have hc : ∑ x, T x * (v : X → ℝ) x =
      ∑ x, (T x - finiteMean p.p T) * (v : X → ℝ) x := by
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hz, mul_zero, sub_zero]
  rw [hc]
  change _ ≤ (∑ x, p.p x * (T x - finiteMean p.p T)^2) *
    ∑ x, (v : X → ℝ) x * (v : X → ℝ) x / p.p x
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
  · exact fun x _ => mul_nonneg (p.pos x).le (sq_nonneg _)
  · exact fun x _ => div_nonneg (mul_self_nonneg _) (p.pos x).le
  · intro x _
    apply le_of_eq
    rw [mul_pow, sq ((v : X → ℝ) x), mul_assoc (p.p x), mul_left_comm (p.p x),
      mul_div_cancel₀ _ (p.pos x).ne']
