-- Prove2me | solution 1 for Annulus.mem_chord
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:06:41.338922+00:00
-- url     : https://prove2.me/submissions/54536f34-34cd-4ba4-8a7c-a7e52073c72c

module
public import Definitions.hex_d6.hex_ee.Def_PlanksLean_Overlap_Geometry
public import Definitions.hex_b5.hex_89.Def_PlanksLean_Overlap_Hull

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
namespace Annulus
theorem _root_.solution {P : Plank} {x : Plane} :
    x ∈ chord P ↔ inner ℝ x P.n = P.mid ∧ ‖x‖ ≤ kRho := by
  simp [chord, Plank.centerLine, mem_closedBall, dist_zero_right]
end Annulus
