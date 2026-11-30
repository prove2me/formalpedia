-- Prove2me | solution 1 for Annulus.abs_sub_mid_le_of_mem_carrierBand
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:14:57.247573+00:00
-- url     : https://prove2.me/submissions/346234ca-59d5-41fd-a71a-be755dca1520

module
public import Definitions.hex_cd.hex_67.Def_PlanksLean_Overlap_Cells
public import Definitions.hex_f8.hex_7d.Def_PlanksLean_Overlap_Carrier
public import Theorems.hex_b7.hex_25.Thm_Annulus_abs_sigma

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
namespace Annulus
theorem _root_.solution {Q : Plank} {σ h : ℝ} (hσ : σ = 1 ∨ σ = -1) {x : Plane}
    (hx : x ∈ carrierBand Q σ h) : |inner ℝ x Q.n - Q.mid| ≤ h := by
  have e : |inner ℝ x Q.n - Q.mid| = |σ * (inner ℝ x Q.n - Q.mid)| := by
    rw [abs_mul, abs_sigma hσ, one_mul]
  rw [e, abs_of_nonneg hx.2.1]; exact hx.2.2
end Annulus
