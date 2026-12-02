-- Prove2me | Theorems.hex_45.hex_f9.Thm_Besicovitch_SixPointPacking_disjoint_ballAt
-- name    : Besicovitch.SixPointPacking.disjoint_ballAt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T10:52:43.574557+00:00
-- url     : https://prove2.me/theorems/45f93360-9cfd-5dc8-a40d-9ad7ddfae2eb
-- title:
--   Six Point Packing: disjoint ball At
-- statement:
--   Same-color physical balls remain disjoint under exact distance scaling.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/Realization.lean#L80-L94
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/Realization.lean#L80-L94

module
public import Definitions.hex_36.hex_0d.Def_Besicovitch_Geometry_BallUnion
public import Definitions.hex_4c.hex_76.Def_Besicovitch_SixPoint_Packing
public import Definitions.hex_b3.hex_42.Def_Besicovitch_SixPoint_Realization
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open scoped BigOperators
open Besicovitch
variable {E : Type*} [PseudoMetricSpace E]
open Besicovitch.SixPointPacking
variable {normalized physical : SixPointConfiguration E}

theorem Besicovitch.SixPointPacking.disjoint_ballAt (packing : SixPointPacking normalized)
    (physical : SixPointConfiguration E) {scale : ℝ} (hscale : 0 ≤ scale)
    (hdistance : ∀ i j : packing.support,
      dist (physical i.1.1 i.1.2) (physical j.1.1 j.1.2) =
        scale * dist (normalized i.1.1 i.1.2) (normalized j.1.1 j.1.2))
    (i j : packing.support) (hij : i ≠ j) (hcolor : i.1.1 = j.1.1) :
    Disjoint (Metric.ball (physical i.1.1 i.1.2) (scale * packing.radius i))
      (Metric.ball (physical j.1.1 j.1.2) (scale * packing.radius j)) := by sorry
