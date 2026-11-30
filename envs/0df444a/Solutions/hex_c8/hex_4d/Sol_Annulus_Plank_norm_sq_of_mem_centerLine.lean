-- Prove2me | solution 1 for Annulus.Plank.norm_sq_of_mem_centerLine
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:10:35.32563+00:00
-- url     : https://prove2.me/submissions/9c7bab75-618f-4983-9ae9-bf03508307bd

module
public import Definitions.hex_b3.hex_15.Def_PlanksLean_Overlap_Defs
public import Definitions.hex_d6.hex_ee.Def_PlanksLean_Overlap_Geometry
public import Theorems.hex_fd.hex_fb.Thm_Annulus_norm_sq_frame
public import Theorems.hex_fe.hex_f8.Thm_Annulus_Plank_mem_centerLine

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
open Annulus.Plank
namespace Annulus.Plank
theorem _root_.solution {P : Plank} {x : Plane} (hx : x ∈ P.centerLine) :
    ‖x‖ ^ 2 = P.mid ^ 2 + inner ℝ x (J P.n) ^ 2 := by
  rw [norm_sq_frame P.norm_n x, mem_centerLine.1 hx]
end Annulus.Plank
