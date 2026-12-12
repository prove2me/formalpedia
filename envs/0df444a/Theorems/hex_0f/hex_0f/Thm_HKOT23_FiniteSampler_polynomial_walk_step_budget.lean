-- Prove2me | Theorems.hex_0f.hex_0f.Thm_HKOT23_FiniteSampler_polynomial_walk_step_budget
-- name    : HKOT23.FiniteSampler.polynomial_walk_step_budget
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-12T17:25:07.056396+00:00
-- url     : https://prove2.me/theorems/0f0fd04d-fac9-57f3-8046-26fc415123ee
-- title:
--   Polynomial walk step budget
-- statement:
--   Polynomial walk step budget.
-- source:
--   Section 5 tomography compilation

import Mathlib

set_option autoImplicit false
set_option linter.all false

theorem HKOT23.FiniteSampler.polynomial_walk_step_budget (A B : ℝ) (hA : 1 ≤ A) (hB : 0 < B) (k : ℕ)
    (b p L : ℕ) (δ lam τ : ℝ) (hτ : 0 < τ) (hτ' : τ ≤ 1/2) (hδ : 0 < δ)
    (hp : (p:ℝ)+1 ≤ 411*((b:ℝ)+1))
    (hδinv : δ⁻¹ ≤ A*((b:ℝ)+1)^k*((p:ℝ)+1)^k)
    (hlam : 0 < lam) (hlam' : lam ≤ 1)
    (hlog : Real.log (1/lam) ≤ B*((b:ℝ)+1)^2*(1+Real.log (1/τ)))
    (hL : (L:ℝ) ≤ 2+Real.log (1/lam)/δ) :
    (L:ℝ) ≤ (2+B*A*411^k)*((b:ℝ)+1)^(2*k+2)*(1+Real.log (1/τ)) := by sorry
