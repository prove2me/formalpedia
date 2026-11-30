-- Prove2me | Theorems.hex_36.hex_32.Thm_QseriesFormalization_Ch10_conjAtom_even_involution
-- name    : QseriesFormalization.Ch10.conjAtom_even_involution
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T23:07:00.394125+00:00
-- url     : https://prove2.me/theorems/363257ec-0927-582e-9672-ea818c4040ec
-- title:
--   Ch10: conj Atom even involution
-- statement:
--   The Ch10 construction uses the conj Atom even involution property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_SignCoherence.lean#L28-L33
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_SignCoherence.lean#L28-L33

import Definitions.hex_b1.hex_e0.Def_QseriesFormalization_Ch10_OneAtom
import Definitions.hex_cc.hex_fa.Def_QseriesFormalization_Ch10_F4
import Definitions.hex_fd.hex_19.Def_QseriesFormalization_Ch10_SignCoherence
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10

theorem QseriesFormalization.Ch10.conjAtom_even_involution (k t : Int) :
    conjAtom (conjAtom (k, 2 * t)) = (k, 2 * t) := by sorry
