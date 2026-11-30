-- Prove2me | Theorems.hex_29.hex_cd.Thm_QseriesFormalization_Ch10_both_good_atom_weights_eq
-- name    : QseriesFormalization.Ch10.both_good_atom_weights_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:31:06.100296+00:00
-- url     : https://prove2.me/theorems/29cd6a9b-d9b1-526a-b780-c6d031ba8bef
-- title:
--   Ch10: both good atom weights eq
-- statement:
--   The Ch10 construction uses the both good atom weights eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_PrimeSignCoherence.lean#L120-L137
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_PrimeSignCoherence.lean#L120-L137

import Definitions.hex_bd.hex_98.Def_QseriesFormalization_Ch10_PrimeExactCount
import Mathlib.Tactic
import Definitions.hex_52.hex_3b.Def_QseriesFormalization_Ch10_PrimeSignCoherence
import Theorems.hex_95.hex_d7.Thm_QseriesFormalization_Ch10_PrimeFinAtom_norm

set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10

theorem QseriesFormalization.Ch10.both_good_atom_weights_eq
    {p : Nat} (hp : Nat.Prime p) (hp10 : p % 10 = 1)
    {x : PhiInt} (hnorm : PhiInt.norm x = -(p : Int))
    (c : GeometricSectorCert x)
    (o : OrientedSectorNormalization (p := p) x c)
    (hleft : Contributes x c.toSectorCert)
    (hright : Contributes (PhiInt.star x) c.reflected.toSectorCert)
    (left : PrimeClassAtom x ((p - 1) / 10))
    (right : PrimeClassAtom (PhiInt.star x) ((p - 1) / 10)) :
    left.atom.weight = right.atom.weight := by sorry
