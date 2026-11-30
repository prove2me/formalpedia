-- Prove2me | Theorems.hex_1a.hex_8a.Thm_BN_isTotallyNonneg_convexRowMatrix
-- name    : BN.isTotallyNonneg_convexRowMatrix
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:01:19.811054+00:00
-- url     : https://prove2.me/theorems/1a8ac40c-206d-4651-ab2c-81cd048e0844
-- title:
--   BN: is Totally Nonneg convex Row Matrix
-- statement:
--   Lemma `lem:convex`: rows `(1, tᵢ, f tᵢ)` of a nonnegative convex `f`
--   vanishing at `0` form a totally nonnegative matrix, for `0 < t₁ ≤ ⋯ ≤ tₖ`.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/TN/Convex.lean#L171-L208
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/TN/Convex.lean#L171-L208

import Definitions.hex_d9.hex_3a.Def_BN_TN_Basic
import Mathlib.Analysis.Convex.Slope
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Definitions.hex_dc.hex_be.Def_BN_TN_Convex
set_option autoImplicit true
open Function Matrix Set
open BN
variable {f : ℝ → ℝ}

theorem BN.isTotallyNonneg_convexRowMatrix
    (hf : ConvexOn ℝ (Ici (0 : ℝ)) f) (hf0 : f 0 = 0)
    (hfnn : ∀ x, 0 ≤ x → 0 ≤ f x) {k : ℕ} {t : Fin k → ℝ}
    (htmono : Monotone t) (htpos : ∀ i, 0 < t i) :
    IsTotallyNonneg (convexRowMatrix f t) := by sorry
