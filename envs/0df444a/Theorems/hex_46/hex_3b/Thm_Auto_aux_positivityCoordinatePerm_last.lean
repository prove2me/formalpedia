-- Prove2me | Theorems.hex_46.hex_3b.Thm_Auto_aux_positivityCoordinatePerm_last
-- name    : Auto.aux_positivityCoordinatePerm_last
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:42:24.756154+00:00
-- url     : https://prove2.me/theorems/463bc812-1a74-4179-b70d-f801da1dfbc4
-- title:
--   Auto: aux positivity Coordinate Perm last
-- statement:
--   Auxiliary formula for the final coordinate after the positivity permutation.
--   It identifies it with the distinguished original coordinate `i`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L9429-L9433
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L9429-L9433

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

theorem Auto.aux_positivityCoordinatePerm_last (k : ℕ) (i : Fin (k + 1))
    (x : RealVector (k + 1)) :
    aux_positivityCoordinatePerm k i x (Fin.last k) = x i := by sorry
