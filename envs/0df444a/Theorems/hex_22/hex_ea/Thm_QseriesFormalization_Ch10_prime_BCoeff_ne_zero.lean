-- Prove2me | Theorems.hex_22.hex_ea.Thm_QseriesFormalization_Ch10_prime_BCoeff_ne_zero
-- name    : QseriesFormalization.Ch10.prime_BCoeff_ne_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:33:35.603208+00:00
-- url     : https://prove2.me/theorems/22ea3026-a13d-5772-928c-4baed6fab303
-- title:
--   Ch10: prime BCoeff ne zero
-- statement:
--   The Ch10 construction uses the prime BCoeff ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_PrimeCoefficientTheorem.lean#L151-L164
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_PrimeCoefficientTheorem.lean#L151-L164

import Definitions.hex_52.hex_3b.Def_QseriesFormalization_Ch10_PrimeSignCoherence
import Definitions.hex_ab.hex_76.Def_QseriesFormalization_Ch10_PrimeIdealInvariant
import Mathlib.Tactic
import Definitions.hex_af.hex_5d.Def_QseriesFormalization_Ch10_PrimeCoefficientTheorem
import Theorems.hex_95.hex_d7.Thm_QseriesFormalization_Ch10_PrimeFinAtom_norm

set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10

theorem QseriesFormalization.Ch10.prime_BCoeff_ne_zero
    {p : Nat} (hp : Nat.Prime p) (hp10 : p % 10 = 1)
    {x : PhiInt} (hnorm : PhiInt.norm x = -(p : Int))
    (c : GeometricSectorCert x)
    (o : OrientedSectorNormalization (p := p) x c)
    (ostar : OrientedSectorNormalization (p := p)
      (PhiInt.star x) c.reflected) :
    BCoeff ((p - 1) / 10) ≠ 0 := by sorry
