-- Prove2me | solution 1 for Annulus.inner_J_frame
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:21:45.725844+00:00
-- url     : https://prove2.me/submissions/d970e8f2-db4a-43a0-b135-f1c4ac267b7f

module
public import Definitions.hex_b5.hex_89.Def_PlanksLean_Overlap_Hull
public import Definitions.hex_cd.hex_67.Def_PlanksLean_Overlap_Cells
public import Theorems.hex_4f.hex_0e.Thm_Annulus_unit_coord


set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
namespace Annulus
theorem _root_.solution {n0 : Plane} (hn0 : ‖n0‖ = 1) (a b : Plane) :
    inner ℝ (J a) b =
      inner ℝ a n0 * inner ℝ b (J n0) - inner ℝ a (J n0) * inner ℝ b n0 := by
  have h := unit_coord hn0
  simp only [inner_eq_coord, J_apply_zero, J_apply_one]
  linear_combination (a 1 * b 0 - a 0 * b 1) * h
end Annulus
