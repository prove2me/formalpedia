-- Prove2me | Theorems.hex_11.hex_bf.Thm_ColomboGeneralK2_Odd_knotAt_ge
-- name    : ColomboGeneralK2.Odd.knotAt_ge
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:42:47.267555+00:00
-- url     : https://prove2.me/theorems/11bf5764-4b63-574f-861e-10f9444a28bc
-- title:
--   Odd: knot At ge
-- statement:
--   The Odd construction uses the knot At ge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddFiniteBSpline.lean#L39-L41
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddFiniteBSpline.lean#L39-L41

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

theorem ColomboGeneralK2.Odd.knotAt_ge {n : Nat} [NeZero n] (K : Fin n → ℝ) (j : Nat) (h : n ≤ j) :
    knotAt K j = K ⟨n - 1, Nat.sub_one_lt (NeZero.ne n)⟩ := by sorry
