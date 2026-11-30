-- Prove2me | Theorems.hex_18.hex_e9.Thm_ColomboGeneralK2_Odd_openKnot_le_s_of_le
-- name    : ColomboGeneralK2.Odd.openKnot_le_s_of_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:55:47.293499+00:00
-- url     : https://prove2.me/theorems/18e933cc-7cc7-5e4f-b071-7f582c17df90
-- title:
--   Odd: open Knot le s of le
-- statement:
--   Order bridge: open-vector entries up to the `s j` position lie at or
--   below `s j`.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddFiniteBSpline.lean#L771-L776
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddFiniteBSpline.lean#L771-L776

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

theorem ColomboGeneralK2.Odd.openKnot_le_s_of_le {m : Nat} (D : TwoFanData m) (hm : 3 ≤ m) (j : Fin m)
    {q : Fin (4 * m - 2)} (hq : (q : Nat) ≤ m - 1 + (D.alpha j : Nat)) :
    D.openKnot q ≤ D.s j := by sorry
