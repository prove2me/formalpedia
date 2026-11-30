-- Prove2me | solution 1 for ColomboGeneralK2.Odd.criticalSplit_isTotallyNonnegative
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:46:54.045146+00:00
-- url     : https://prove2.me/submissions/3b920089-35d6-490d-9b0e-6ad1c4a0e77f

import Definitions.hex_71.hex_20.Def_ColomboGeneralK2_OddSeparatedPowers
import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Definitions.hex_39.hex_df.Def_ColomboGeneralK2_OddCriticalSplitBridge
import Theorems.hex_9f.hex_dd.Thm_ColomboGeneralK2_Odd_criticalSplit_matrixMinor_nonneg

set_option autoImplicit true
open scoped BigOperators
open ColomboGeneralK2 ColomboGeneralK2.Odd
namespace ColomboGeneralK2.Odd
theorem _root_.solution
    {n : Nat} (H B C : Matrix (Fin n) (Fin n) ℝ)
    (hfactor : H = B * C)
    (hB : IsTotallyNonnegative B) (hC : IsTotallyNonnegative C) :
    IsTotallyNonnegative H := by
  intro k rows cols
  exact criticalSplit_matrixMinor_nonneg H B C hfactor hB hC rows cols
end ColomboGeneralK2.Odd
