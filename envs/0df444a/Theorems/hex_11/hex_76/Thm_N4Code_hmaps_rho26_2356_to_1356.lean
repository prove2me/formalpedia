-- Prove2me | Theorems.hex_11.hex_76.Thm_N4Code_hmaps_rho26_2356_to_1356
-- name    : N4Code.hmaps_rho26_2356_to_1356
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:12:22.580803+00:00
-- url     : https://prove2.me/theorems/11763042-d506-4f18-95e2-bf193162cb0a
-- title:
--   N4 Code: hmaps rho26 2356 to 1356
-- statement:
--   `rho26` maps types {2,3,5,6} into {1,3,5,6}.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L2660-L2663
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L2660-L2663

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.hmaps_rho26_2356_to_1356 (v : ℕ) (hv : v ∈ ({2,3,5,6} : Finset ℕ)) :
    colVal (rowPermute rho26 (colOfNat v)) ∈ ({1,3,5,6} : Finset ℕ) := by sorry
