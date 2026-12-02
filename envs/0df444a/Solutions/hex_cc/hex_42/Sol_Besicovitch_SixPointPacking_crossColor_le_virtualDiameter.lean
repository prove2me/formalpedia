-- Prove2me | solution 1 for Besicovitch.SixPointPacking.crossColor_le_virtualDiameter
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T10:52:37.320163+00:00
-- url     : https://prove2.me/submissions/b1af42a8-eb63-4e15-aa8f-d60db1b9b3f7

module
public import Definitions.hex_a4.hex_b1.Def_Besicovitch_SixPoint_Configuration
public import Mathlib.Data.Finset.Lattice.Fold
public import Definitions.hex_4c.hex_76.Def_Besicovitch_SixPoint_Packing
public import Theorems.hex_5a.hex_4e.Thm_Besicovitch_SixPointPacking_dist_le_virtualDiameter

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open scoped BigOperators
open Besicovitch
variable {E : Type*} [PseudoMetricSpace E]
open Besicovitch.SixPointPacking
variable {configuration : SixPointConfiguration E} (packing : SixPointPacking configuration)
namespace Besicovitch.SixPointPacking
theorem _root_.solution {lower : ℝ}
    (hcross : ∀ redLabel blueLabel,
      (.red, redLabel) ∈ packing.support → (.blue, blueLabel) ∈ packing.support →
        lower ≤ dist (configuration .red redLabel) (configuration .blue blueLabel)) :
    lower ≤ packing.virtualDiameter := by
  obtain ⟨redLabel, hred⟩ := packing.meets_color .red
  obtain ⟨blueLabel, hblue⟩ := packing.meets_color .blue
  let red : packing.support := ⟨(.red, redLabel), hred⟩
  let blue : packing.support := ⟨(.blue, blueLabel), hblue⟩
  exact (hcross redLabel blueLabel hred hblue).trans (packing.dist_le_virtualDiameter red blue)
end Besicovitch.SixPointPacking
