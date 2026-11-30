-- Prove2me | Theorems.hex_36.hex_1e.Thm_Auto_aux_measurePreserving_fourBlockReorder
-- name    : Auto.aux_measurePreserving_fourBlockReorder
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:32:38.886466+00:00
-- url     : https://prove2.me/theorems/361e3148-da43-540b-a78b-333c5c1eeb9a
-- title:
--   Auto: aux measure Preserving four Block Reorder
-- statement:
--   Haar preservation of the four-block Fubini reordering.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L1184-L1237
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L1184-L1237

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

theorem Auto.aux_measurePreserving_fourBlockReorder (k d : ℕ) :
    MeasurePreserving (aux_fourBlockReorder k d) volume volume := by sorry
