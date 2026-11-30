-- Prove2me | Theorems.hex_00.hex_7a.Thm_ColomboGeneralK2_Odd_splineOn_congr
-- name    : ColomboGeneralK2.Odd.splineOn_congr
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:55:38.831361+00:00
-- url     : https://prove2.me/theorems/007a81c8-5bc6-49bd-a218-019e6f58aac8
-- title:
--   Odd: spline On congr
-- statement:
--   The B-spline recursion is invariant under pointwise equality of the
--   clamped knot sequence.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddFiniteBSpline.lean#L342-L348
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddFiniteBSpline.lean#L342-L348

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

theorem ColomboGeneralK2.Odd.splineOn_congr {n : Nat} [NeZero n] {K K' : Fin n → ℝ}
    (h : knotAt K = knotAt K') (i k : Nat) (y : ℝ) :
    splineOn K i k y = splineOn K' i k y := by sorry
