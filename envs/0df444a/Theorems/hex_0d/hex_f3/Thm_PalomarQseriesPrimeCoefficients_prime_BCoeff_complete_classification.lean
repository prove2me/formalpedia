-- Prove2me | Theorems.hex_0d.hex_f3.Thm_PalomarQseriesPrimeCoefficients_prime_BCoeff_complete_classification
-- name    : PalomarQseriesPrimeCoefficients.prime_BCoeff_complete_classification
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:45:58.032136+00:00
-- url     : https://prove2.me/theorems/0df323e3-efc7-5b79-9a03-0e384f7ca5d2
-- title:
--   Palomar Qseries Prime Coefficients: prime BCoeff complete classification
-- statement:
--   The complete classification combines the four-value theorem with
--   generator existence and the certificate-uniform magnitude/iota criterion.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/Solution.lean#L150-L175
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/Solution.lean#L150-L175

import Definitions.hex_fa.hex_35.Def_PalomarQseriesPrimeCoefficients_Public
import Definitions.hex_a4.hex_b2.Def_PalomarQseriesPrimeCoefficients
import Definitions.hex_9a.hex_53.Def_PalomarQseriesPrimeCoefficients_Solution
import Theorems.hex_95.hex_d7.Thm_QseriesFormalization_Ch10_PrimeFinAtom_norm

set_option autoImplicit true
open PalomarQseriesPrimeCoefficients
noncomputable section

theorem PalomarQseriesPrimeCoefficients.prime_BCoeff_complete_classification
    {p : Nat} (hp : Nat.Prime p) (hp10 : p % 10 = 1) :
    BCoeff ((p - 1) / 10) ∈ ({-2, -1, 1, 2} : Set Int) ∧
    (∃ x : PhiInt, PhiInt.norm x = -(p : Int)) ∧
    ∀ {x : PhiInt}, PhiInt.norm x = -(p : Int) →
      Nonempty (GeometricSectorCert x) ∧
      ∀ c : GeometricSectorCert x,
        (BCoeff ((p - 1) / 10)).natAbs = 2 ↔
          iotaCert x c.toSectorCert = 1 := by sorry
