-- Prove2me | Theorems.hex_3b.hex_4e.Thm_QseriesFormalization_Ch10_PrimeFinAtom_kr_packConeAtom
-- name    : QseriesFormalization.Ch10.PrimeFinAtom.kr_packConeAtom
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T23:49:03.236962+00:00
-- url     : https://prove2.me/theorems/3b4e7019-8de5-5a93-add1-cec76a002477
-- title:
--   Prime Fin Atom: kr pack Cone Atom
-- statement:
--   The Prime Fin Atom construction uses the kr pack Cone Atom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_PrimeFiniteAtoms.lean#L202-L222
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_PrimeFiniteAtoms.lean#L202-L222

import Definitions.hex_75.hex_9f.Def_QseriesFormalization_Ch10_GeometricReflection
import Definitions.hex_d5.hex_79.Def_QseriesFormalization_Ch10_PrimeBridge
import Mathlib.Tactic
import Definitions.hex_f1.hex_c5.Def_QseriesFormalization_Ch10_PrimeFiniteAtoms
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
open QseriesFormalization.Ch10.PrimeFinAtom

theorem QseriesFormalization.Ch10.PrimeFinAtom.kr_packConeAtom {N : Nat} (k r : Int)
    (hc : InCones k r) (hE : E k r = (N : Int)) :
    (packConeAtom k r hc hE).kr = (k, r) := by sorry
