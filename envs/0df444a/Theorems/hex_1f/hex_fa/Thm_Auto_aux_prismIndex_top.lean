-- Prove2me | Theorems.hex_1f.hex_fa.Thm_Auto_aux_prismIndex_top
-- name    : Auto.aux_prismIndex_top
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:38:33.284507+00:00
-- url     : https://prove2.me/theorems/1ffa7dcf-f22c-4943-8a6d-03cefcea5641
-- title:
--   Auto: aux prism Index top
-- statement:
--   At the top prism level, the sole simplex index is the final function index.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L2145-L2150
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L2145-L2150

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

theorem Auto.aux_prismIndex_top (n : ℕ) (hn : 1 ≤ n) :
    prismIndex (n := n) (k := n) hn le_rfl (aux_topFiberIndex n) = aux_topIndex n hn := by sorry
