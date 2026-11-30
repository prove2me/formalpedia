-- Prove2me | Theorems.hex_3c.hex_fe.Thm_N4Code_word_eq_iff_ones
-- name    : N4Code.word_eq_iff_ones
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:29:31.356881+00:00
-- url     : https://prove2.me/theorems/3cfefdc7-2c8b-4f8b-87b3-bdd5b76ec28f
-- title:
--   N4 Code: word eq iff ones
-- statement:
--   Two words agree iff they agree on the set of positions where each is 1.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L3798-L3815
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L3798-L3815

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

theorem N4Code.word_eq_iff_ones {n : ℕ} (x y : Word n) :
    x = y ↔ ∀ u : Fin n, x u = true ↔ y u = true := by sorry
