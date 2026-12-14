-- Prove2me | solution 1 for SymBreakQGT.lemma_J_34
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-12-14T06:03:38.748641+00:00
-- url     : https://prove2.me/submissions/96e83582-466d-43d4-a5d5-ff8430e182b5

import Mathlib
import Definitions.hex_fc.hex_7d.Def_SymBreakQGT_Basic

open Matrix Filter Asymptotics SymBreakQGT
open scoped ComplexOrder Manifold ContDiff Topology ENNReal

theorem solution (N : ℕ) (H : Fin (N + 1) → Type*) [∀ r, NormedAddCommGroup (H r)]
    [∀ r, InnerProductSpace ℂ (H r)] [∀ r, CompleteSpace (H r)]
    (A : ∀ r s, H s →L[ℂ] H r) (M : ℝ)
    (hrow : ∀ r, ∑ s, ‖A r s‖ ≤ M) (hcol : ∀ s, ∑ r, ‖A r s‖ ≤ M) :
    ∀ x : PiLp 2 H, ‖(WithLp.toLp 2 (fun r => ∑ s, A r s (x s)) : PiLp 2 H)‖ ≤ M * ‖x‖ := by
  intro x
  have hM : 0 ≤ M := le_trans (Finset.sum_nonneg fun _ _ => norm_nonneg _) (hrow 0)
  have row (r : Fin (N+1)) :
      ‖∑ s, A r s (x s)‖ ^ 2 ≤ M * ∑ s, ‖A r s‖ * ‖x s‖ ^ 2 := by
    have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun s => Real.sqrt ‖A r s‖) (fun s => Real.sqrt ‖A r s‖ * ‖x s‖)
    simp only [← mul_assoc, ← sq, mul_pow, Real.sq_sqrt (norm_nonneg _)] at cs
    refine le_trans (pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans
      (Finset.sum_le_sum fun s _ => (A r s).le_opNorm (x s))) 2) ?_
    exact cs.trans (mul_le_mul_of_nonneg_right (hrow r) (by positivity))
  apply le_of_sq_le_sq _ (by positivity)
  rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2]
  refine (Finset.sum_le_sum (fun r _ => row r)).trans ?_
  rw [← Finset.mul_sum, sq M, mul_assoc, Finset.sum_comm]
  apply mul_le_mul_of_nonneg_left _ hM
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ => ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (hcol s) (sq_nonneg _)
