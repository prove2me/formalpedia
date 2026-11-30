-- Prove2me | Theorems.hex_40.hex_11.Thm_ColomboGeneralK2_Odd_criticalSplit_determinant_nonnegative
-- name    : ColomboGeneralK2.Odd.criticalSplit_determinant_nonnegative
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:47:43.163486+00:00
-- url     : https://prove2.me/theorems/40119795-3d70-5599-a64f-dedb4c930df9
-- title:
--   Odd: critical Split determinant nonnegative
-- statement:
--   Paper-sized determinant specialization of the rectangular Marsden
--   bridge.  The intermediate dimension is exactly `3*m-1`, while both the
--   split matrix and its determinant have order `2*m`.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddCriticalSplitBridge.lean#L85-L94
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddCriticalSplitBridge.lean#L85-L94

import Definitions.hex_71.hex_20.Def_ColomboGeneralK2_OddSeparatedPowers
import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Definitions.hex_39.hex_df.Def_ColomboGeneralK2_OddCriticalSplitBridge
set_option autoImplicit true
open scoped BigOperators
open ColomboGeneralK2 ColomboGeneralK2.Odd

theorem ColomboGeneralK2.Odd.criticalSplit_determinant_nonnegative {m : Nat}
    (H : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ)
    (B : Matrix (Fin (2 * m)) (Fin (3 * m - 1)) ℝ)
    (C : Matrix (Fin (3 * m - 1)) (Fin (2 * m)) ℝ)
    (hfactor : H = B * C)
    (hB : IsTotallyNonnegative B) (hC : IsTotallyNonnegative C) :
    0 ≤ H.det := by sorry
