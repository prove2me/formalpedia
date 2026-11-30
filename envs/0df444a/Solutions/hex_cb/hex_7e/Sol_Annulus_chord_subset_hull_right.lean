-- Prove2me | solution 1 for Annulus.chord_subset_hull_right
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:18:28.126292+00:00
-- url     : https://prove2.me/submissions/5f635077-9643-4e0a-9fa7-e5b7c7cb16fd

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
theorem _root_.solution (P Q : Plank) : chord Q ⊆ hull P Q :=
  subset_union_right.trans (subset_convexHull ℝ _)
end Annulus
