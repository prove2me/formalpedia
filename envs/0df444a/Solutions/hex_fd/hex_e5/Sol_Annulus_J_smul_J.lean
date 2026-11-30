-- Prove2me | solution 1 for Annulus.J_smul_J
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:16:12.704305+00:00
-- url     : https://prove2.me/submissions/0119f372-9498-4914-bc98-eb0bdb1cfa3e

module
public import Definitions.hex_d6.hex_ee.Def_PlanksLean_Overlap_Geometry
public import Definitions.hex_b5.hex_89.Def_PlanksLean_Overlap_Hull
public import Theorems.hex_7b.hex_4d.Thm_Annulus_J_J
public import Theorems.hex_b7.hex_a2.Thm_Annulus_J_smul


set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
namespace Annulus
theorem _root_.solution (σ : ℝ) (n : Plane) : J (-σ • J n) = σ • n := by
  rw [J_smul, J_J]; module
end Annulus
