-- Prove2me | solution 1 for Kyprianou.Ch09.AppellLane.geometricCountMoment
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T20:24:13.719283+00:00
-- url     : https://prove2.me/submissions/b8654eff-881d-410e-9ed6-99727086b3eb

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal

/-- A count dominated by geometric weights has all shifted power moments. -/
theorem solution (μ : Measure ℕ) (r : ℝ) (hr : 0 < r) (h1 : r < 1) (n : ℕ)
    (hμ : ∀ m : ℕ, μ {m} ≤ ENNReal.ofReal (r^m)) :
    (∫⁻ m, ENNReal.ofReal (((m : ℝ) + 1)^n) ∂μ) < ⊤ := by
  have hnorm : ‖r‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_pos hr] using h1
  have hS := summable_pow_mul_geometric_of_norm_lt_one n hnorm
  have hS' : Summable (fun m : ℕ => ((m : ℝ) + 1)^n * r^m) := by
    have hs : Summable (fun m : ℕ => ((m+1 : ℕ) : ℝ)^n * r^(m+1)) :=
      (summable_nat_add_iff 1).2 hS
    apply (hs.mul_right r⁻¹).congr
    intro m
    simp [pow_succ, Nat.cast_add, ← mul_assoc, hr.ne']
  rw [lintegral_countable']
  refine lt_of_le_of_lt (ENNReal.tsum_le_tsum fun m => ?_) hS'.tsum_ofReal_lt_top
  rw [ENNReal.ofReal_mul (by positivity)]
  gcongr <;> exact hμ m
