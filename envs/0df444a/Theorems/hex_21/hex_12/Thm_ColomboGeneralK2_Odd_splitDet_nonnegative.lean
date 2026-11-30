-- Prove2me | Theorems.hex_21.hex_12.Thm_ColomboGeneralK2_Odd_splitDet_nonnegative
-- name    : ColomboGeneralK2.Odd.splitDet_nonnegative
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T01:44:00.532141+00:00
-- url     : https://prove2.me/theorems/211259db-b9e5-5fca-a13c-02f437eb20af
-- title:
--   Odd: split Det nonnegative
-- statement:
--   Elementwise paper-facing form of the full paired split-determinant
--   inequality.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddMainTheorem.lean#L45-L51
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddMainTheorem.lean#L45-L51

import Definitions.hex_7d.hex_3f.Def_ColomboGeneralK2_OddCriticalSplit
import Definitions.hex_44.hex_9a.Def_ColomboGeneralK2_OddDegreeZeroBoundary
import Definitions.hex_40.hex_d9.Def_ColomboGeneralK2_OddVolterra
import Definitions.hex_27.hex_e4.Def_ColomboGeneralK2_OddMVP1Endgame
import Definitions.hex_f1.hex_6f.Def_ColomboGeneralK2_OddMainTheorem
set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section

theorem ColomboGeneralK2.Odd.splitDet_nonnegative {m p : Nat}
    (hm : 2 ≤ m) (hmp : m - 2 ≤ p)
    {x : Fin (2 * m) → Real} (hx : StrictMono x)
    {s u : Fin m → Real} (hs : StrictMono s) (hu : StrictMono u)
    (hpair : Paired s u) :
    0 ≤ splitDet p x s u := by sorry
