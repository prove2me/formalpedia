-- Prove2me | solution 1 for greenPot_eq_integral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:10:55.090836+00:00
-- url     : https://prove2.me/submissions/8ac08366-d5e7-4bfc-821c-ee25c5ef2fb8

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_cf.hex_99.Thm_integrable_log_mul
public import Theorems.hex_9a.hex_64.Thm_integrable_reflPot_integrand

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate
variable {F : ℂ → ℝ} {M ρ : ℝ}
theorem _root_.solution (hf : BddSupp F M ρ) (w : ℂ) :
    greenPot F w = ∫ η, diskGreen w η * F η := by
  unfold greenPot reflPot logPot diskGreen
  rw [← integral_sub (integrable_reflPot_integrand hf w) (integrable_log_mul hf w),
    ← integral_div]
  congr 1; funext η; ring
