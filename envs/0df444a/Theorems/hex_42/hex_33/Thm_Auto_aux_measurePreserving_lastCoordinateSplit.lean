-- Prove2me | Theorems.hex_42.hex_33.Thm_Auto_aux_measurePreserving_lastCoordinateSplit
-- name    : Auto.aux_measurePreserving_lastCoordinateSplit
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:47:54.490144+00:00
-- url     : https://prove2.me/theorems/42337471-ce9c-56bf-924e-497e63cdc0ce
-- title:
--   Auto: aux measure Preserving last Coordinate Split
-- statement:
--   Haar preservation of the final-coordinate splitting used in the lift shear.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L4931-L4950
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L4931-L4950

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

theorem Auto.aux_measurePreserving_lastCoordinateSplit (k : ℕ) :
    MeasurePreserving (aux_lastCoordinateSplit k) volume volume := by sorry
