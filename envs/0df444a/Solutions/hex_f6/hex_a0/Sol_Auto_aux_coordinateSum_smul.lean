-- Prove2me | solution 1 for Auto.aux_coordinateSum_smul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:06:33.949839+00:00
-- url     : https://prove2.me/submissions/b779c167-1f70-432f-8d54-f994df462c38

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution {d : ℕ} (c : ℝ) (x : RealVector d) :
    coordinateSum (c • x) = c * coordinateSum x := by
  simp [coordinateSum, Finset.mul_sum]
end Auto
