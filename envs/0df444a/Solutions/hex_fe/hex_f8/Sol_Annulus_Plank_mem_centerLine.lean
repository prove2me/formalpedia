-- Prove2me | solution 1 for Annulus.Plank.mem_centerLine
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:06:12.504359+00:00
-- url     : https://prove2.me/submissions/d14103cb-3dab-4243-86ab-3e6d11565806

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
namespace Annulus.Plank
theorem _root_.solution {P : Plank} {x : Plane} : x ∈ P.centerLine ↔ inner ℝ x P.n = P.mid :=
  Iff.rfl
end Annulus.Plank
