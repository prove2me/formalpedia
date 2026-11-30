-- Prove2me | solution 1 for holL_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T16:24:35.660766+00:00
-- url     : https://prove2.me/submissions/4a1e7d3a-73ee-45b7-af51-19aab6209093

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology
variable {G : ℂ → ℂ} (k : ℝ)
theorem _root_.solution (F : ℂ → ℂ) (r : ℝ) :
    holL F k r = ((k ^ 2 / 2 : ℝ) : ℂ) •
      ((holH F k r * star (holR F k r)) * holA F k r * star (holH F k r * star (holR F k r))) := by
  simp only [holL, holQ, holA, star_mul, star_star, mul_smul_comm, smul_mul_assoc, mul_assoc]
