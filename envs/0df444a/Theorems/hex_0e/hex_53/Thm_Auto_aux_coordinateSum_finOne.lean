-- Prove2me | Theorems.hex_0e.hex_53.Thm_Auto_aux_coordinateSum_finOne
-- name    : Auto.aux_coordinateSum_finOne
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:41:20.698943+00:00
-- url     : https://prove2.me/theorems/0e53131d-5fdc-5942-b24d-88de8f41ecec
-- title:
--   Auto: aux coordinate Sum fin One
-- statement:
--   Auxiliary simplification of the coordinate sum in a one-dimensional fibre.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L2171-L2172
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L2171-L2172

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

theorem Auto.aux_coordinateSum_finOne (x : RealVector 1) : coordinateSum x = x 0 := by sorry
