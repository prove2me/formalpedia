-- Prove2me | Theorems.hex_0d.hex_4b.Thm_N4Code_c0form_replaced_not_equiv_c0form
-- name    : N4Code.c0form_replaced_not_equiv_c0form
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:58:14.582202+00:00
-- url     : https://prove2.me/theorems/0d4bffdc-51dc-5fe1-936e-f6e72acdc278
-- title:
--   N4 Code: c0form replaced not equiv c0form
-- statement:
--   Replacing a 0-column of a C0-form code with |0| ≥ 2 breaks
--   C0-form-equivalence: the result is not equivalent to any C0-form code.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Nbig.lean#L669-L692
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Nbig.lean#L669-L692

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.c0form_replaced_not_equiv_c0form {n : ℕ} (C : Code n) (h : C0form C) (t : Fin n)
    (ht : C t = col0) (h2 : 2 ≤ count C 0) :
    ¬ ∃ C0 : Code n, Equivalent (replaceColumn C t col3) C0 ∧ C0form C0 := by sorry
