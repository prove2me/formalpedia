-- Prove2me | Theorems.hex_0a.hex_30.Thm_Auto_aux_measurePreserving_prismTailSplit
-- name    : Auto.aux_measurePreserving_prismTailSplit
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:16:58.735509+00:00
-- url     : https://prove2.me/theorems/0a30fbba-82cd-4f09-b92f-2af0bbb0eca4
-- title:
--   Auto: aux measure Preserving prism Tail Split
-- statement:
--   Haar preservation of splitting a real vector at one coordinate.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L1500-L1502
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L1500-L1502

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

theorem Auto.aux_measurePreserving_prismTailSplit (d : ℕ) (j : Fin (d + 1)) :
    MeasurePreserving (aux_prismTailSplitEquiv d j) volume volume := by sorry
