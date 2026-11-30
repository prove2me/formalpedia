-- Prove2me | solution 1 for Annulus.inner_sq_add_inner_J_sq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:04:13.462139+00:00
-- url     : https://prove2.me/submissions/c865a2e3-aaa0-4463-817d-69f0eb32cd11

module
public import Definitions.hex_67.hex_b6.Def_PlanksLean_Annulus
public import Definitions.hex_62.hex_2e.Def_PlanksLean_Overlap_Basic

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
namespace Annulus
theorem _root_.solution (x y : Plane) :
    inner ℝ x y ^ 2 + inner ℝ (J x) y ^ 2 = ‖x‖ ^ 2 * ‖y‖ ^ 2 := by
  rw [inner_eq_coord, inner_eq_coord, norm_sq_eq_coord, norm_sq_eq_coord]; simp; ring
end Annulus
