-- Prove2me | Theorems.hex_38.hex_30.Thm_N4Code_exists_goodWord_one
-- name    : N4Code.exists_goodWord_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:10:09.149638+00:00
-- url     : https://prove2.me/theorems/38309c2f-c780-4c57-b073-6fd1735adbaf
-- title:
--   N4 Code: exists good Word one
-- statement:
--   A word with prescribed per-type weights and the fixed bit y t = true,
--   where t is a type-1 column.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L908-L1015
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L908-L1015

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.exists_goodWord_one {n : ℕ} (C : Code n) (k : ℕ → ℕ) (t : Fin n)
    (ht : colVal (C t) = 1) (hk1 : 1 ≤ k 1)
    (hk : ∀ i ∈ Finset.Icc 0 15, k i ≤ count C i) :
    ∃ y : Word n, y t = true ∧ ∀ i ∈ Finset.Icc 0 15, w_i C i y = k i := by sorry
