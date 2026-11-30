-- Prove2me | solution 1 for Annulus.two_div_pi_mul_le_sin
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:07:43.739756+00:00
-- url     : https://prove2.me/submissions/6a65a2b8-cb18-4e24-b47d-4d2f3fdded49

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
namespace Annulus
theorem _root_.solution {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ π / 2) :
    2 / π * x ≤ Real.sin x := by
  have := Real.mul_le_sin hx hx'
  linarith
end Annulus
