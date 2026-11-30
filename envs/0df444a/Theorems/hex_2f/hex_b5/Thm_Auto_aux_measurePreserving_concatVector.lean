-- Prove2me | Theorems.hex_2f.hex_b5.Thm_Auto_aux_measurePreserving_concatVector
-- name    : Auto.aux_measurePreserving_concatVector
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:20:26.048749+00:00
-- url     : https://prove2.me/theorems/2fb551a1-19fe-59e5-a4c9-6f2b76298d89
-- title:
--   Auto: aux measure Preserving concat Vector
-- statement:
--   Haar preservation of the coordinate concatenation used in the cube form.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L805-L811
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L805-L811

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

theorem Auto.aux_measurePreserving_concatVector (n k : ℕ) (hkn : k ≤ n) :
    MeasurePreserving (aux_concatVectorEquiv n k hkn) volume volume := by sorry
