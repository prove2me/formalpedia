-- Prove2me | solution 1 for Besicovitch.Example.hausdorffMeasure_graphMap_image_cell_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:09:08.992701+00:00
-- url     : https://prove2.me/submissions/c7b6d32e-3026-45fd-a3cc-3407c057aa6e

module
public import Definitions.hex_88.hex_ef.Def_Besicovitch_Example_Cover
public import Mathlib.MeasureTheory.Measure.Regular
public import Definitions.hex_7d.hex_66.Def_Besicovitch_Example_Hull
public import Theorems.hex_bc.hex_ab.Thm_Besicovitch_Example_cellLength_pos
public import Theorems.hex_ec.hex_a0.Thm_Besicovitch_Example_hausdorffMeasure_graphMap_image_Ico_le
public import Theorems.hex_e4.hex_5b.Thm_Besicovitch_Example_volume_cell


set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
open Besicovitch Besicovitch.Example
namespace Besicovitch.Example
theorem _root_.solution {n : ℕ} (i : ℤ) :
    μH[1] (graphMap '' cell n i) ≤ 2 * volume (cell n i) := by
  have hpos := cellLength_pos n
  have h := hausdorffMeasure_graphMap_image_Ico_le
    (a := i * cellLength n) (b := (i + 1) * cellLength n) (by nlinarith)
  have h2 : (2 : ℝ≥0∞) * ENNReal.ofReal (cellLength n) =
      ENNReal.ofReal (2 * cellLength n) := by
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  rw [volume_cell, h2]
  refine h.trans (le_of_eq ?_)
  congr 1; ring
end Besicovitch.Example
