-- Prove2me | solution 1 for Annulus.abs_inner_le_norm_of_unit
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:08:22.717909+00:00
-- url     : https://prove2.me/submissions/88b94522-b407-4361-9b16-670ba2eb0151

module
public import Definitions.hex_b5.hex_89.Def_PlanksLean_Overlap_Hull
public import Definitions.hex_cd.hex_67.Def_PlanksLean_Overlap_Cells

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
namespace Annulus
theorem _root_.solution {a : Plane} (ha : ‖a‖ = 1) (x : Plane) :
    |inner ℝ x a| ≤ ‖x‖ := by
  have := abs_real_inner_le_norm x a; rwa [ha, mul_one] at this
end Annulus
