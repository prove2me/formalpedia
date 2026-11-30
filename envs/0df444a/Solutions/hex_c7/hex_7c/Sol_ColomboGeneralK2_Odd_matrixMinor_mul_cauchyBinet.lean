-- Prove2me | solution 1 for ColomboGeneralK2.Odd.matrixMinor_mul_cauchyBinet
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:26:09.163745+00:00
-- url     : https://prove2.me/submissions/1e37dcaf-e7e0-42d6-be57-b0fca38fbc6b

import Definitions.hex_71.hex_20.Def_ColomboGeneralK2_OddSeparatedPowers
import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Definitions.hex_39.hex_df.Def_ColomboGeneralK2_OddCriticalSplitBridge
import Theorems.hex_ec.hex_b7.Thm_ColomboGeneralK2_Odd_submatrix_mul_eq_mul_submatrix
import Theorems.hex_04.hex_04.Thm_ColomboGeneralK2_OddSeparatedPowers_rectangular_det_mul


set_option autoImplicit true
open scoped BigOperators
open ColomboGeneralK2 ColomboGeneralK2.Odd
namespace ColomboGeneralK2.Odd
theorem _root_.solution
    {r n c k : Nat} (B : Matrix (Fin r) (Fin n) ℝ)
    (C : Matrix (Fin n) (Fin c) ℝ)
    (rows : Fin k ↪o Fin r) (cols : Fin k ↪o Fin c) :
    matrixMinor (B * C) rows cols =
      ∑ middle : Fin k ↪o Fin n,
        matrixMinor B rows middle * matrixMinor C middle cols := by
  rw [matrixMinor, submatrix_mul_eq_mul_submatrix,
    OddSeparatedPowers.rectangular_det_mul]
  rfl
end ColomboGeneralK2.Odd
