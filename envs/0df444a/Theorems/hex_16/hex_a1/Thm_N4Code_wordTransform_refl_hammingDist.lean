-- Prove2me | Theorems.hex_16.hex_a1.Thm_N4Code_wordTransform_refl_hammingDist
-- name    : N4Code.wordTransform_refl_hammingDist
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:00:00.235943+00:00
-- url     : https://prove2.me/theorems/16a16fb4-def9-53f5-b754-2726f0a23872
-- title:
--   N4 Code: word Transform refl hamming Dist
-- statement:
--   The identity word transform preserves Hamming distance.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L1795-L1800
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L1795-L1800

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.wordTransform_refl_hammingDist {n : ℕ} (f : Fin n → Bool) (x y : Word n) :
    hammingDist (wordTransform (Equiv.refl (Fin n)) f x) (wordTransform (Equiv.refl (Fin n)) f y) = hammingDist x y := by sorry
