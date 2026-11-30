-- Prove2me | Theorems.hex_3a.hex_0e.Thm_Auto_aux_measurePreserving_singlyCancellativeA2GroupedLastCoordinateMap
-- name    : Auto.aux_measurePreserving_singlyCancellativeA2GroupedLastCoordinateMap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T02:23:06.367451+00:00
-- url     : https://prove2.me/theorems/3a0e0dbe-e605-4c9f-b4ad-9dbca0d43912
-- title:
--   Auto: aux measure Preserving singly Cancellative A2 Grouped Last Coordinate Map
-- statement:
--   Haar preservation of the final-coordinate insertion used in the grouped A²
--   map.  This is an immediate component of
--   `aux_measurePreserving_singlyCancellativeA2CoordinatesGrouped`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L5145-L5158
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L5145-L5158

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

theorem Auto.aux_measurePreserving_singlyCancellativeA2GroupedLastCoordinateMap (k d : ℕ) :
    MeasurePreserving (aux_singlyCancellativeA2GroupedLastCoordinateMap k d) volume volume := by sorry
