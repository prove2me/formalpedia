-- Prove2me | Theorems.hex_18.hex_a6.Thm_ColomboGeneralK2_Odd_splineOn_succ
-- name    : ColomboGeneralK2.Odd.splineOn_succ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:42:50.668446+00:00
-- url     : https://prove2.me/theorems/18a63ad0-f369-515e-936d-72c7679aaf5a
-- title:
--   Odd: spline On succ
-- statement:
--   The Odd construction uses the spline On succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddFiniteBSpline.lean#L95-L98
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddFiniteBSpline.lean#L95-L98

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

theorem ColomboGeneralK2.Odd.splineOn_succ {n : Nat} [NeZero n] (K : Fin n → ℝ) (i k : Nat) (y : ℝ) :
    splineOn K i (k + 1) y =
      wLK K i k y * splineOn K i k y + wRK K i k y * splineOn K (i + 1) k y := by sorry
