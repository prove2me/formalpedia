-- Prove2me | Theorems.hex_48.hex_ab.Thm_Auto_aux_positivityIndexPerm_apply_succAbove
-- name    : Auto.aux_positivityIndexPerm_apply_succAbove
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:42:34.268833+00:00
-- url     : https://prove2.me/theorems/48aba96c-a87f-4d68-81c9-68fa2e127131
-- title:
--   Auto: aux positivity Index Perm apply succ Above
-- statement:
--   Auxiliary formula for the remaining coordinates of `aux_positivityIndexPerm`;
--   it is used to preserve the literal erased vector in the kernel.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L9382-L9384
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L9382-L9384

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

theorem Auto.aux_positivityIndexPerm_apply_succAbove (k : ℕ) (i : Fin (k + 1))
    (j : Fin k) : aux_positivityIndexPerm k i (i.succAbove j) = j.castSucc := by sorry
