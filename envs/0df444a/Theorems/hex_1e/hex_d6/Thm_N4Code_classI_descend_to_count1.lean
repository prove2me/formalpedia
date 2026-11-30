-- Prove2me | Theorems.hex_1e.hex_d6.Thm_N4Code_classI_descend_to_count1
-- name    : N4Code.classI_descend_to_count1
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:59:20.383282+00:00
-- url     : https://prove2.me/theorems/1ed6745e-ea3e-4649-ba40-dead651d6eb5
-- title:
--   N4 Code: class I descend to count1
-- statement:
--   Iterating the descent reaches a Class-I code with |1| = 1 that is no
--   worse than the original (`thm:condition_optimalcode` (Theorem 4) proof step).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Nbig.lean#L2079-L2104
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Nbig.lean#L2079-L2104

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.classI_descend_to_count1 {n : ℕ} (hn : n > 3)
    (hcond : ∀ C : Code n, ClassI C → count C 1 ≥ 3 → ∀ t : Fin n, C t = col1 →
      UniversalBetter (replaceColumn C t (argminType C)) C)
    {C : Code n} (h : ClassI C) :
    ∃ Ck : Code n, ClassI Ck ∧ count Ck 1 = 1 ∧ UniversalBetter Ck C := by sorry
