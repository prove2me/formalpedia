-- Prove2me | solution 1 for Besicovitch.isOpen_finiteBallUnion
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:20:25.595754+00:00
-- url     : https://prove2.me/submissions/2ff3c5b1-9ba5-490a-ba89-b75721a0d344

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
namespace Besicovitch
theorem _root_.solution {support : Finset ι} (center : support → X)
    (radius : support → ℝ) : IsOpen (finiteBallUnion support center radius) :=
  isOpen_iUnion fun _ ↦ Metric.isOpen_ball
end Besicovitch
