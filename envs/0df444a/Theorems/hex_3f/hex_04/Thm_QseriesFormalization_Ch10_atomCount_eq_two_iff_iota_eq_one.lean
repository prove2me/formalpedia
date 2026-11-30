-- Prove2me | Theorems.hex_3f.hex_04.Thm_QseriesFormalization_Ch10_atomCount_eq_two_iff_iota_eq_one
-- name    : QseriesFormalization.Ch10.atomCount_eq_two_iff_iota_eq_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:29:17.180314+00:00
-- url     : https://prove2.me/theorems/3f04cbdf-3511-5df8-bfd7-3deecb90e214
-- title:
--   Ch10: atom Count eq two iff iota eq one
-- statement:
--   The Ch10 construction uses the atom Count eq two iff iota eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_PrimeExactCount.lean#L165-L184
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_PrimeExactCount.lean#L165-L184

import Definitions.hex_e2.hex_10.Def_QseriesFormalization_Ch10_PrimeClassDistinct
import Mathlib.Tactic
import Definitions.hex_bd.hex_98.Def_QseriesFormalization_Ch10_PrimeExactCount
import Theorems.hex_95.hex_d7.Thm_QseriesFormalization_Ch10_PrimeFinAtom_norm

set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10

theorem QseriesFormalization.Ch10.atomCount_eq_two_iff_iota_eq_one
    {p : Nat} (hp : Nat.Prime p) (hp10 : p % 10 = 1)
    {x : PhiInt} (hnorm : PhiInt.norm x = -(p : Int))
    (c : GeometricSectorCert x)
    (o : OrientedSectorNormalization (p := p) x c)
    (ostar : OrientedSectorNormalization (p := p)
      (PhiInt.star x) c.reflected) :
    atomCount ((p - 1) / 10) = 2 ↔
      iotaCert x c.toSectorCert = 1 := by sorry
