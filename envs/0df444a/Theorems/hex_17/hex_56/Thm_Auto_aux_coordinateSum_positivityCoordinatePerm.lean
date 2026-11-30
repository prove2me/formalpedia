-- Prove2me | Theorems.hex_17.hex_56.Thm_Auto_aux_coordinateSum_positivityCoordinatePerm
-- name    : Auto.aux_coordinateSum_positivityCoordinatePerm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:42:26.907164+00:00
-- url     : https://prove2.me/theorems/17569de5-32b5-48f5-b158-b2cea8929e91
-- title:
--   Auto: aux coordinate Sum positivity Coordinate Perm
-- statement:
--   Auxiliary invariance of the coordinate sum under the positivity permutation.
--   This preserves the scalar kernel coordinate in the prism form.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L9439-L9450
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L9439-L9450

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

theorem Auto.aux_coordinateSum_positivityCoordinatePerm (k : ℕ) (i : Fin (k + 1))
    (x : RealVector (k + 1)) :
    coordinateSum (aux_positivityCoordinatePerm k i x) = coordinateSum x := by sorry
