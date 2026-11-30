-- Prove2me | Theorems.hex_02.hex_a6.Thm_QseriesFormalization_Ch10_atomCount_eq_one_or_two_at_prime
-- name    : QseriesFormalization.Ch10.atomCount_eq_one_or_two_at_prime
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:22:22.013291+00:00
-- url     : https://prove2.me/theorems/02a6d4de-a63a-5d1b-8320-8cb27f3a0729
-- title:
--   Ch10: atom Count eq one or two at prime
-- statement:
--   The Ch10 construction uses the atom Count eq one or two at prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_PrimeCoefficientTheorem.lean#L129-L149
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_PrimeCoefficientTheorem.lean#L129-L149

import Definitions.hex_52.hex_3b.Def_QseriesFormalization_Ch10_PrimeSignCoherence
import Definitions.hex_ab.hex_76.Def_QseriesFormalization_Ch10_PrimeIdealInvariant
import Mathlib.Tactic
import Definitions.hex_af.hex_5d.Def_QseriesFormalization_Ch10_PrimeCoefficientTheorem
import Theorems.hex_95.hex_d7.Thm_QseriesFormalization_Ch10_PrimeFinAtom_norm

set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10

theorem QseriesFormalization.Ch10.atomCount_eq_one_or_two_at_prime
    {p : Nat} (hp : Nat.Prime p) (hp10 : p % 10 = 1)
    {x : PhiInt} (hnorm : PhiInt.norm x = -(p : Int))
    (c : GeometricSectorCert x)
    (o : OrientedSectorNormalization (p := p) x c)
    (ostar : OrientedSectorNormalization (p := p)
      (PhiInt.star x) c.reflected) :
    atomCount ((p - 1) / 10) = 1 ∨
      atomCount ((p - 1) / 10) = 2 := by sorry
