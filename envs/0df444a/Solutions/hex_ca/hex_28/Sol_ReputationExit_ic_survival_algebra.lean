-- Prove2me | solution 1 for ReputationExit.ic_survival_algebra
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T12:28:40.582357+00:00
-- url     : https://prove2.me/submissions/3a89bcfd-02b3-47b6-a484-ac45782373a0

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Data.Real.Basic

set_option autoImplicit false

namespace ReputationExit

theorem ic_survival_algebra_main (f f0 k : ℝ) (hf0 : 0 ≤ f0) (hf01 : f0 < 1)
    (hf : 0 ≤ f) (hf1 : f < 1) :
    (f0 / (1 - f0) ≤ f * (1 - k) / (1 - f) ↔ k * f * (1 - f0) ≤ f - f0) ∧
      (k * (1 - f0) ≤ f - f0 → 0 ≤ k → f0 / (1 - f0) ≤ f * (1 - k) / (1 - f)) := by
  have h1 : 0 < 1 - f0 := by linarith
  have h2 : 0 < 1 - f := by linarith
  have key : f0 / (1 - f0) ≤ f * (1 - k) / (1 - f) ↔ k * f * (1 - f0) ≤ f - f0 := by
    rw [div_le_div_iff₀ h1 h2]
    constructor <;> intro h <;> nlinarith
  refine ⟨key, fun h hk => key.2 ?_⟩
  have : k * f * (1 - f0) ≤ k * (1 - f0) := by
    have := mul_le_mul_of_nonneg_left hf1.le (mul_nonneg hk h1.le)
    nlinarith
  linarith

end ReputationExit

open ReputationExit in
theorem solution (f f0 k : ℝ) (hf0 : 0 ≤ f0) (hf01 : f0 < 1)
    (hf : 0 ≤ f) (hf1 : f < 1) :
    (f0 / (1 - f0) ≤ f * (1 - k) / (1 - f) ↔ k * f * (1 - f0) ≤ f - f0) ∧
      (k * (1 - f0) ≤ f - f0 → 0 ≤ k → f0 / (1 - f0) ≤ f * (1 - k) / (1 - f)) :=
  ReputationExit.ic_survival_algebra_main f f0 k hf0 hf01 hf hf1
