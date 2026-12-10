-- Prove2me | solution 1 for Mata2024.Bridges.discountedPriorSegmentCharges
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T18:42:16.345408+00:00
-- url     : https://prove2.me/submissions/ea5e5d4a-cf25-417f-8629-390e98928a7d

import Mathlib
open MeasureTheory
open scoped ENNReal
set_option autoImplicit false

theorem solution (W B G : ℕ → ℝ≥0∞) (δ k : ℝ≥0∞)
    (hW₀ : W 0 ≤ 1) (hW : ∀ n,W (n+1) ≤ W n) :
    let S (n : ℕ) := Nat.casesOn (motive := fun _ => ℝ≥0∞) n δ (fun j => k*B j)
    (∑' n,W n*(G n+S n)) ≤ (∑' n,W n*G n)+δ+k*(∑' n,W n*B n) := by
  dsimp only
  let S (n : ℕ) := Nat.casesOn (motive := fun _ => ℝ≥0∞) n δ (fun j => k*B j)
  change (∑' n,W n*(G n+S n)) ≤ _
  simp_rw [mul_add]
  rw [ENNReal.tsum_add,add_assoc]
  refine add_le_add le_rfl ?_
  rw [tsum_eq_zero_add' ENNReal.summable]
  change W 0*δ+(∑' n,W (n+1)*(k*B n)) ≤ _
  have hx : W 0*δ ≤ δ := (mul_le_mul' hW₀ le_rfl).trans_eq (one_mul δ)
  refine add_le_add hx ?_
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum (fun n => ?_)
  rw [mul_left_comm]
  exact mul_le_mul' le_rfl (mul_le_mul' (hW n) le_rfl)
