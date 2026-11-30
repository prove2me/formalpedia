-- Prove2me | Theorems.hex_40.hex_00.Thm_Auto_aux_measurePreserving_baseReorderOne
-- name    : Auto.aux_measurePreserving_baseReorderOne
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:59:48.121384+00:00
-- url     : https://prove2.me/theorems/4000ca4b-b34d-5b6c-9156-56fad86834d0
-- title:
--   Auto: aux measure Preserving base Reorder One
-- statement:
--   Auxiliary for Proposition `Auto.positivityM_memW0`, formalized as
--    `positivityM_nonnegative`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L1924-L1951
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L1924-L1951

module
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

theorem Auto.aux_measurePreserving_baseReorderOne (n : ℕ) :
    MeasurePreserving (aux_baseReorderOne n) volume volume := by sorry
