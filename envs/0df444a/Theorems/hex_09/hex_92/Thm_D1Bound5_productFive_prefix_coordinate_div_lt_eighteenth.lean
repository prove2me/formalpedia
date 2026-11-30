-- Prove2me | Theorems.hex_09.hex_92.Thm_D1Bound5_productFive_prefix_coordinate_div_lt_eighteenth
-- name    : D1Bound5.productFive_prefix_coordinate_div_lt_eighteenth
-- status  : Proved
-- author  : @tp
-- created : 2026-10-23T23:17:27.593205+00:00
-- url     : https://prove2.me/theorems/0992438a-224a-4eef-b9a5-40ac60a0b868
-- title:
--   Product Five prefix coordinate div lt eighteenth
-- statement:
--   Ordered last-four-entry growth implies a ratio bound for every prefix coordinate.
-- source:
--   D1Bound5/ProductFiveSchurNear.lean, lines 132-159, SHA-256 41fb9ec594163d876190b1b792f704711b1efa26be2083527f01269e758125bf. Project: https://github.com/tomislav-math/d1-bound5-lean

import Lean.Util.CollectAxioms
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.Sqrt
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Definitions.hex_d0.hex_d5.Def_D1Bound5_ProductFiveMatrixBridge_Definitions

section
open Matrix
open scoped Matrix.Norms.L2Operator

namespace D1Bound5










theorem _root_.D1Bound5.productFive_prefix_coordinate_div_lt_eighteenth
    (t : Fin 5 → ℂ)
    (hmon : Monotone (fun i => ‖t i‖))
    (hb : (3 : ℝ) ≤ ‖t 1‖)
    (hlarge : 2 * ‖t 1‖ * ‖t 2‖ * ‖t 3‖ < ‖t 4‖)
    (i : Fin 4) :
    ‖fivePrefixValues t i / t 4‖ < (1/18 : ℝ) := by sorry

end D1Bound5
end
