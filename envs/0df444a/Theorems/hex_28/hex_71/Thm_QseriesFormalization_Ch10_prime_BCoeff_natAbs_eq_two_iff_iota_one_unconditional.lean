-- Prove2me | Theorems.hex_28.hex_71.Thm_QseriesFormalization_Ch10_prime_BCoeff_natAbs_eq_two_iff_iota_one_unconditional
-- name    : QseriesFormalization.Ch10.prime_BCoeff_natAbs_eq_two_iff_iota_one_unconditional
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:22:05.254167+00:00
-- url     : https://prove2.me/theorems/2871510e-00e4-5176-8976-75860b23fbe0
-- title:
--   Ch10: prime BCoeff nat Abs eq two iff iota one unconditional
-- statement:
--   Prime magnitude classification for any norm-negative generator and its
--   geometric normalization.  The two mod-five orientations are constructed
--   internally, so they are not premises of the public theorem.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_PrimeCoefficientTheorem.lean#L116-L127
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_PrimeCoefficientTheorem.lean#L116-L127

import Definitions.hex_52.hex_3b.Def_QseriesFormalization_Ch10_PrimeSignCoherence
import Definitions.hex_ab.hex_76.Def_QseriesFormalization_Ch10_PrimeIdealInvariant
import Mathlib.Tactic
import Definitions.hex_af.hex_5d.Def_QseriesFormalization_Ch10_PrimeCoefficientTheorem
import Theorems.hex_95.hex_d7.Thm_QseriesFormalization_Ch10_PrimeFinAtom_norm

set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10

theorem QseriesFormalization.Ch10.prime_BCoeff_natAbs_eq_two_iff_iota_one_unconditional
    {p : Nat} (hp : Nat.Prime p) (hp10 : p % 10 = 1)
    {x : PhiInt} (hnorm : PhiInt.norm x = -(p : Int))
    (c : GeometricSectorCert x) :
    (BCoeff ((p - 1) / 10)).natAbs = 2 ↔
      iotaCert x c.toSectorCert = 1 := by sorry
