-- Prove2me | Theorems.hex_43.hex_ff.Thm_QseriesFormalization_Ch10_contributes_of_primeClassAtom
-- name    : QseriesFormalization.Ch10.contributes_of_primeClassAtom
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:10:33.388395+00:00
-- url     : https://prove2.me/theorems/43ffcf97-42a2-53aa-a83c-080cd8a694fb
-- title:
--   Ch10: contributes of prime Class Atom
-- statement:
--   Converse half of the class bridge.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_PrimeClassBridge.lean#L154-L162
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_PrimeClassBridge.lean#L154-L162

import Definitions.hex_f1.hex_c5.Def_QseriesFormalization_Ch10_PrimeFiniteAtoms
import Mathlib.Tactic
import Definitions.hex_84.hex_2b.Def_QseriesFormalization_Ch10_PrimeClassBridge
import Theorems.hex_95.hex_d7.Thm_QseriesFormalization_Ch10_PrimeFinAtom_norm

set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10

theorem QseriesFormalization.Ch10.contributes_of_primeClassAtom
    {p : Nat} (hp : Nat.Prime p) (hp10 : p % 10 = 1)
    {x : PhiInt} (hnorm : PhiInt.norm x = -(p : Int))
    (c : GeometricSectorCert x)
    (o : OrientedSectorNormalization (p := p) x c)
    (a : PrimeClassAtom x ((p - 1) / 10)) :
    Contributes x c.toSectorCert := by sorry
