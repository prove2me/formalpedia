-- Prove2me | solution 1 for Annulus.norm_sq_frame
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:07:22.605126+00:00
-- url     : https://prove2.me/submissions/a9780421-af2f-4af6-b7a6-2d96f98eb7b7

module
public import Definitions.hex_b3.hex_15.Def_PlanksLean_Overlap_Defs
public import Definitions.hex_d6.hex_ee.Def_PlanksLean_Overlap_Geometry
public import Theorems.hex_f2.hex_70.Thm_Annulus_inner_sq_add_inner_J_sq


set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
namespace Annulus
theorem _root_.solution {e : Plane} (he : ‖e‖ = 1) (x : Plane) :
    ‖x‖ ^ 2 = inner ℝ x e ^ 2 + inner ℝ x (J e) ^ 2 := by
  have h := inner_sq_add_inner_J_sq e x
  rw [he, one_pow, one_mul] at h
  rw [← h, real_inner_comm e x, real_inner_comm (J e) x]
end Annulus
