-- Prove2me | solution 2 for Annulus.Plank.mem_centerLine
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:02:06.910318+00:00
-- url     : https://prove2.me/submissions/e7ff61bb-03f7-4431-8255-a5f7cf553ecd

module
public import Definitions.hex_b3.hex_15.Def_PlanksLean_Overlap_Defs
public import Definitions.hex_d6.hex_ee.Def_PlanksLean_Overlap_Geometry
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
open Annulus.Plank
theorem solution {P : Plank} {x : Plane} : x ∈ P.centerLine ↔ inner ℝ x P.n = P.mid := by 
  exact Iff.rfl
