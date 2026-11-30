-- Prove2me | Theorems.hex_0c.hex_33.Thm_ColomboGeneralK2_Odd_criticalSplitDet_tieFree_nonneg
-- name    : ColomboGeneralK2.Odd.criticalSplitDet_tieFree_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T01:18:29.385226+00:00
-- url     : https://prove2.me/theorems/0c337bdd-4db5-59b3-ac94-7904f0b27c7d
-- title:
--   Odd: critical Split Det tie Free nonneg
-- statement:
--   The tie-free critical split determinant is nonnegative.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddCriticalTieFree.lean#L32-L43
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddCriticalTieFree.lean#L32-L43

import Definitions.hex_a8.hex_fe.Def_ColomboGeneralK2_OddMarsdenFactorization
import Definitions.hex_65.hex_7f.Def_ColomboGeneralK2_OddBSplineCollocation
import Definitions.hex_39.hex_df.Def_ColomboGeneralK2_OddCriticalSplitBridge
import Definitions.hex_f8.hex_4e.Def_ColomboGeneralK2_OddTwoFanTN
import Definitions.hex_3a.hex_03.Def_ColomboGeneralK2_OddMVP1Signatures
import Definitions.hex_01.hex_d3.Def_ColomboGeneralK2_OddCriticalTieFree
set_option autoImplicit true
open scoped BigOperators
open ColomboGeneralK2 ColomboGeneralK2.Odd

theorem ColomboGeneralK2.Odd.criticalSplitDet_tieFree_nonneg {m : Nat} (D : TwoFanData m) (hm : 3 ≤ m)
    (x : Fin (2 * m) → ℝ) (hx : StrictMono x)
    (hinside : SamplesInsideAnchors D x) :
    0 ≤ splitDet (m - 2) x D.s D.u := by sorry
