-- Prove2me | Theorems.hex_45.hex_4d.Thm_N4Code_universalStrictBetter_of_dCode_le_lt
-- name    : N4Code.universalStrictBetter_of_dCode_le_lt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T20:36:44.431266+00:00
-- url     : https://prove2.me/theorems/454d9c28-52dc-51f9-ba51-7e09ccb33824
-- title:
--   N4 Code: universal Strict Better of d Code le lt
-- statement:
--   General strictness: dCode-wise domination plus a strict point gives
--   λ_{C'} > λ_C universally.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/FiniteN.lean#L693-L711
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/FiniteN.lean#L693-L711

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Definitions.hex_ef.hex_c1.Def_N4Code_Performance
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Definitions.hex_9a.hex_fb.Def_N4Code_FiniteN
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.universalStrictBetter_of_dCode_le_lt {n : ℕ} (C C' : Code n)
    (hle : ∀ y : Word n, dCode C' y ≤ dCode C y)
    (hlt : ∃ y : Word n, dCode C' y < dCode C y) :
    UniversalStrictBetter C' C := by sorry
