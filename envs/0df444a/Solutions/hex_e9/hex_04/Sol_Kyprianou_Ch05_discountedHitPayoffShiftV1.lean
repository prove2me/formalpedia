-- Prove2me | solution 1 for Kyprianou.Ch05.discountedHitPayoffShiftV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T23:49:40.129043+00:00
-- url     : https://prove2.me/submissions/9a9cc798-0170-434a-ba37-1e2b78820714

import Mathlib.Data.ENNReal.Inv
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring
open Filter Set Function Topology
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Translate positive times after s by subtracting s. The exponential discount factors by exp(-s), and the spatial equality is equivalent to the shifted increment equality. -/
theorem solution
    (f : ℝ≥0 → ℝ) (s : ℝ≥0) (x : ℝ) :
    (⨆ t : Ioi s, if f t = x then ENNReal.ofReal (Real.exp (-((t : ℝ≥0) : ℝ))) else 0) =
      ENNReal.ofReal (Real.exp (-(s : ℝ))) *
        (⨆ u : Ioi (0 : ℝ≥0),
          if f (s + u) - f s = x - f s
          then ENNReal.ofReal (Real.exp (-((u : ℝ≥0) : ℝ))) else 0) := by
  classical
  rw [ENNReal.mul_iSup]
  have he (u : ℝ≥0) :
      ENNReal.ofReal (Real.exp (-(s : ℝ))) *
        (if f (s + u) - f s = x - f s
          then ENNReal.ofReal (Real.exp (-(u : ℝ))) else 0) =
      (if f (s + u) = x then ENNReal.ofReal (Real.exp (-((s + u : ℝ≥0) : ℝ))) else 0) := by
    simp only [sub_left_inj]
    split_ifs
    · rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 1
      rw [NNReal.coe_add]
      ring
    · simp
  simp_rw [he]
  apply le_antisymm
  · refine iSup_le fun t => ?_
    have ht : s < (t : ℝ≥0) := t.property
    let u : Ioi (0 : ℝ≥0) := ⟨t - s, tsub_pos_of_lt ht⟩
    have hu : s + (u : ℝ≥0) = t := by
      dsimp [u]
      exact add_tsub_cancel_of_le ht.le
    simpa only [hu] using (le_iSup (fun v : Ioi (0 : ℝ≥0) =>
      if f (s + v) = x then ENNReal.ofReal (Real.exp (-((s + v : ℝ≥0) : ℝ))) else 0) u)
  · refine iSup_le fun u => ?_
    let t : Ioi s := ⟨s + u, lt_add_of_pos_right s u.property⟩
    exact le_iSup (fun v : Ioi s =>
      if f v = x then ENNReal.ofReal (Real.exp (-((v : ℝ≥0) : ℝ))) else 0) t

