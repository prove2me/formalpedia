-- Prove2me | Theorems.hex_2b.hex_4f.Thm_ColomboGeneralK2_Odd_selectorMatrix_isTotallyNonnegative
-- name    : ColomboGeneralK2.Odd.selectorMatrix_isTotallyNonnegative
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:50:16.920224+00:00
-- url     : https://prove2.me/theorems/2b4ff17a-8541-5ba4-8fbe-91a9ff5bb16c
-- title:
--   Odd: selector Matrix is Totally Nonnegative
-- statement:
--   A selector matrix with strictly increasing columns is totally nonnegative.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddBSplineCollocation.lean#L132-L185
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddBSplineCollocation.lean#L132-L185

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Order.Interval.Finset.Fin
import Definitions.hex_be.hex_0d.Def_ColomboGeneralK2_OddBSplineRefinement
import Definitions.hex_c0.hex_b7.Def_ColomboGeneralK2_OddFiniteBSpline
import Definitions.hex_39.hex_df.Def_ColomboGeneralK2_OddCriticalSplitBridge
import Definitions.hex_f0.hex_4d.Def_ColomboGeneralK2_OddTwoFanData
import Definitions.hex_65.hex_7f.Def_ColomboGeneralK2_OddBSplineCollocation
set_option autoImplicit true
open scoped BigOperators
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section

theorem ColomboGeneralK2.Odd.selectorMatrix_isTotallyNonnegative {r N : Nat} (p : Fin r → Fin N) (hp : StrictMono p) :
    IsTotallyNonnegative (fun i j => if j = p i then 1 else 0) := by sorry
