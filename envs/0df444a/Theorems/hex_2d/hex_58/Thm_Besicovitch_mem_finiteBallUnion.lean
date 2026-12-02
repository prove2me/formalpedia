-- Prove2me | Theorems.hex_2d.hex_58.Thm_Besicovitch_mem_finiteBallUnion
-- name    : Besicovitch.mem_finiteBallUnion
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:12:01.150694+00:00
-- url     : https://prove2.me/theorems/2d5891eb-8e72-58ef-948c-61c4ea4bbf29
-- title:
--   Besicovitch: mem finite Ball Union
-- statement:
--   Membership in a finite ball union is witnessed by one supported ball.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Geometry/BallUnion.lean#L34-L38
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Geometry/BallUnion.lean#L34-L38

module
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Definitions.hex_36.hex_0d.Def_Besicovitch_Geometry_BallUnion
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Set
open Besicovitch
variable {X ι : Type*} [PseudoMetricSpace X]

theorem Besicovitch.mem_finiteBallUnion {support : Finset ι} {center : support → X}
    {radius : support → ℝ} {x : X} :
    x ∈ finiteBallUnion support center radius ↔
      ∃ i : support, x ∈ Metric.ball (center i) (radius i) := by sorry
