-- Prove2me | solution 1 for ColomboGeneralK2.Odd.matrixMinor_mul_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:26:47.441287+00:00
-- url     : https://prove2.me/submissions/04eab3d7-c7e1-4355-aa4e-7ef66a8a3a2f

import Definitions.hex_71.hex_20.Def_ColomboGeneralK2_OddSeparatedPowers
import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Definitions.hex_39.hex_df.Def_ColomboGeneralK2_OddCriticalSplitBridge
import Theorems.hex_c7.hex_7c.Thm_ColomboGeneralK2_Odd_matrixMinor_mul_cauchyBinet

set_option autoImplicit true
open scoped BigOperators
open ColomboGeneralK2 ColomboGeneralK2.Odd
namespace ColomboGeneralK2.Odd
theorem _root_.solution
    {r n c k : Nat} (B : Matrix (Fin r) (Fin n) ℝ)
    (C : Matrix (Fin n) (Fin c) ℝ)
    (hB : IsTotallyNonnegative B) (hC : IsTotallyNonnegative C)
    (rows : Fin k ↪o Fin r) (cols : Fin k ↪o Fin c) :
    0 ≤ matrixMinor (B * C) rows cols := by
  rw [matrixMinor_mul_cauchyBinet]
  apply Finset.sum_nonneg
  intro middle _
  exact mul_nonneg (hB k rows middle) (hC k middle cols)
end ColomboGeneralK2.Odd
