-- Prove2me | Theorems.hex_2a.hex_af.Thm_QseriesFormalization_Ch10_PrimeFinAtom_class_cover
-- name    : QseriesFormalization.Ch10.PrimeFinAtom.class_cover
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:13:28.015661+00:00
-- url     : https://prove2.me/theorems/2aaf86fa-24f1-523b-8dec-ad76ca84280e
-- title:
--   Prime Fin Atom: class cover
-- statement:
--   The Prime Fin Atom construction uses the class cover property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_PrimeClassBridge.lean#L176-L189
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_PrimeClassBridge.lean#L176-L189

import Definitions.hex_f1.hex_c5.Def_QseriesFormalization_Ch10_PrimeFiniteAtoms
import Mathlib.Tactic
import Definitions.hex_84.hex_2b.Def_QseriesFormalization_Ch10_PrimeClassBridge
import Theorems.hex_95.hex_d7.Thm_QseriesFormalization_Ch10_PrimeFinAtom_norm

set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10

theorem QseriesFormalization.Ch10.PrimeFinAtom.class_cover
    {p : Nat} (hp : Nat.Prime p) (hp10 : p % 10 = 1)
    {x : PhiInt} (hnorm : PhiInt.norm x = -(p : Int))
    (a : PrimeFinAtom ((p - 1) / 10)) :
    sameIdeal x a.beta ∨ sameIdeal (PhiInt.star x) a.beta := by sorry
