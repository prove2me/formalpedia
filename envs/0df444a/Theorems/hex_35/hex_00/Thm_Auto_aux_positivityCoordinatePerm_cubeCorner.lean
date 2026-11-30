-- Prove2me | Theorems.hex_35.hex_00.Thm_Auto_aux_positivityCoordinatePerm_cubeCorner
-- name    : Auto.aux_positivityCoordinatePerm_cubeCorner
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:43:16.453136+00:00
-- url     : https://prove2.me/theorems/35009fc6-ddea-4c90-aa43-a3ad7f2592ea
-- title:
--   Auto: aux positivity Coordinate Perm cube Corner
-- statement:
--   Auxiliary compatibility of the positivity coordinate permutation with a cube
--   corner; it is the finite-dimensional part of the prism-form transport.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L9566-L9580
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L9566-L9580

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

theorem Auto.aux_positivityCoordinatePerm_cubeCorner (k : ℕ) (i : Fin (k + 1))
    (y : RealVector (k + 1) × RealVector (k + 1))
    (h : Fin (k + 1) → Fin 2) :
    aux_positivityCoordinatePerm k i (cubeCorner y h) =
      cubeCorner (aux_positivityCoordinatePerm k i y.1,
        aux_positivityCoordinatePerm k i y.2) (aux_positivityCubeEquiv k i h) := by sorry
