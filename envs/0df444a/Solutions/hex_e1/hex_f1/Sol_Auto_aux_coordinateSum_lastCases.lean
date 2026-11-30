-- Prove2me | solution 1 for Auto.aux_coordinateSum_lastCases
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T16:21:43.31905+00:00
-- url     : https://prove2.me/submissions/78647820-3a51-4445-9275-9d69c270c2b8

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
theorem _root_.solution (k : ℕ) (r : ℝ) (y : RealVector k) :
    coordinateSum (Fin.lastCases r (fun i => y i)) = coordinateSum y + r := by
  unfold coordinateSum
  rw [Fin.sum_univ_castSucc]
  simp
end Auto
