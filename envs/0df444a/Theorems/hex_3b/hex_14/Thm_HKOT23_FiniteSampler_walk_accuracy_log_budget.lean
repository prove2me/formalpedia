-- Prove2me | Theorems.hex_3b.hex_14.Thm_HKOT23_FiniteSampler_walk_accuracy_log_budget
-- name    : HKOT23.FiniteSampler.walk_accuracy_log_budget
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-09T16:34:44.465083+00:00
-- url     : https://prove2.me/theorems/3b146f32-aee0-5c5a-8ec7-918667f5ba6f
-- title:
--   Logarithmic accuracy budget for the HKOT walk
-- statement:
--   The moment accuracy required for HKOT is positive, at most one, and its reciprocal logarithm is at most quadratic in the qubit count and linear in the reciprocal-error logarithm.
-- source:
--   Section 5 tomography compilation for https://arxiv.org/abs/2609.40331

import Mathlib

set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 1500000

theorem HKOT23.FiniteSampler.walk_accuracy_log_budget (A : ℝ) (hA : 1 ≤ A) :
    ∃ B : ℝ, 0 < B ∧ ∀ (b m : ℕ) (τ : ℝ), 0 < τ → τ ≤ 1/2 →
      0 < m → (m : ℝ) ≤ A*(2:ℝ)^b/τ →
      let d : ℝ := (2:ℝ)^b
      let r := Real.sqrt τ/2000
      let p := ⌈204*(Real.log d+1)⌉₊
      let lam := (((1/d^100)/2)*r^(2*p))/((d+1+(m:ℝ)*d^2)^(2*p)*(m:ℝ)*Real.sqrt d)
      0 < lam ∧ lam ≤ 1 ∧ Real.log (1/lam) ≤ B*(b+1:ℝ)^2*(1+Real.log (1/τ)) := by sorry
