-- Prove2me | solution 1 for Auto.aux_coordinateSum_eraseVector
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T16:12:23.207657+00:00
-- url     : https://prove2.me/submissions/f2c21d70-5f6e-4319-93b2-c6017f96bc3c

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
theorem _root_.solution (d : ℕ) (j : Fin (d + 1))
    (t : RealVector (d + 1)) :
    coordinateSum t = t j + coordinateSum (eraseVector j t) := by
  unfold coordinateSum eraseVector
  rw [Fin.sum_univ_succAbove _ j]
end Auto
