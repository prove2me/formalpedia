-- Prove2me | Theorems.hex_06.hex_14.Thm_ColomboGeneralK2_Odd_TwoFanData_openKnot_u_neighbor
-- name    : ColomboGeneralK2.Odd.TwoFanData.openKnot_u_neighbor
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:55:45.868138+00:00
-- url     : https://prove2.me/theorems/06147a8f-dc4d-47b6-b1a9-4fbadced9a63
-- title:
--   Two Fan Data: open Knot u neighbor
-- statement:
--   The Two Fan Data construction uses the open Knot u neighbor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddFiniteBSpline.lean#L692-L735
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddFiniteBSpline.lean#L692-L735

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
open ColomboGeneralK2.Odd.TwoFanData

theorem ColomboGeneralK2.Odd.TwoFanData.openKnot_u_neighbor {m : Nat} (D : TwoFanData m) (hm : 3 ≤ m) (j : Fin m) :
    D.openKnot (D.mergeOpenIndex (D.beta j)) <
      D.openKnot ⟨m - 1 + (D.beta j : Nat) + 1, by
        have hb := (D.beta j).isLt
        have hm' := D.hm
        omega⟩ := by sorry
