-- Prove2me | Theorems.hex_0f.hex_a7.Thm_QseriesFormalization_Ch10_PrimeFinAtom_weight_eq_one_or_neg_one
-- name    : QseriesFormalization.Ch10.PrimeFinAtom.weight_eq_one_or_neg_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T23:53:40.897965+00:00
-- url     : https://prove2.me/theorems/0fa7ac6e-6115-56a1-92b7-ebed16176346
-- title:
--   Prime Fin Atom: weight eq one or neg one
-- statement:
--   The Prime Fin Atom construction uses the weight eq one or neg one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_PrimeFiniteAtoms.lean#L224-L228
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_PrimeFiniteAtoms.lean#L224-L228

import Definitions.hex_75.hex_9f.Def_QseriesFormalization_Ch10_GeometricReflection
import Definitions.hex_d5.hex_79.Def_QseriesFormalization_Ch10_PrimeBridge
import Mathlib.Tactic
import Definitions.hex_f1.hex_c5.Def_QseriesFormalization_Ch10_PrimeFiniteAtoms
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
open QseriesFormalization.Ch10.PrimeFinAtom

theorem QseriesFormalization.Ch10.PrimeFinAtom.weight_eq_one_or_neg_one {N : Nat} (a : PrimeFinAtom N) :
    a.weight = 1 ∨ a.weight = -1 := by sorry
