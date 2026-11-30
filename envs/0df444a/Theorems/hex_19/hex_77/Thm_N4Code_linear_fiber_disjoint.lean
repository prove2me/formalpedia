-- Prove2me | Theorems.hex_19.hex_77.Thm_N4Code_linear_fiber_disjoint
-- name    : N4Code.linear_fiber_disjoint
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:06:05.550149+00:00
-- url     : https://prove2.me/theorems/19777eda-4af7-4cb5-88c4-a4beb4351fcb
-- title:
--   N4 Code: linear fiber disjoint
-- statement:
--   The type fibers of a linear code are pairwise disjoint.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L2248-L2254
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L2248-L2254

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.linear_fiber_disjoint {n3 n5 n6 : ℕ} {i j : ℕ} (hij : i ≠ j) :
    Disjoint (fiber (linearCode n3 n5 n6) i) (fiber (linearCode n3 n5 n6) j) := by sorry
