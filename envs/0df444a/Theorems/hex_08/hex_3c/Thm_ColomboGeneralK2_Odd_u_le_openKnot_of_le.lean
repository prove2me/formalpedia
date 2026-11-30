-- Prove2me | Theorems.hex_08.hex_3c.Thm_ColomboGeneralK2_Odd_u_le_openKnot_of_le
-- name    : ColomboGeneralK2.Odd.u_le_openKnot_of_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:55:59.440936+00:00
-- url     : https://prove2.me/theorems/083cf19b-36a0-5318-85f0-0b0e9769c4f8
-- title:
--   Odd: u le open Knot of le
-- statement:
--   Order bridge: open-vector entries from the `u j` position onward lie at
--   or above `u j`.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddFiniteBSpline.lean#L798-L803
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddFiniteBSpline.lean#L798-L803

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Ring.Finset
import Definitions.hex_dd.hex_c2.Def_ColomboGeneralK2_OddTwoFanKnotOrder
import Definitions.hex_a3.hex_58.Def_ColomboGeneralK2_OddDeBruijnSignatures
import Definitions.hex_c0.hex_b7.Def_ColomboGeneralK2_OddFiniteBSpline
set_option autoImplicit true
open scoped BigOperators
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section

theorem ColomboGeneralK2.Odd.u_le_openKnot_of_le {m : Nat} (D : TwoFanData m) (hm : 3 ≤ m) (j : Fin m)
    {q : Fin (4 * m - 2)} (hq : m - 1 + (D.beta j : Nat) ≤ (q : Nat)) :
    D.u j ≤ D.openKnot q := by sorry
