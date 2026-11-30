-- Prove2me | Theorems.hex_43.hex_dc.Thm_D1Bound5_finiteA5_residual_sum_identity
-- name    : D1Bound5.finiteA5_residual_sum_identity
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T01:30:53.355989+00:00
-- url     : https://prove2.me/theorems/43dc9713-d0e0-4514-91f2-40c1280575e1
-- title:
--   Finite A5 residual sum identity
-- statement:
--   Auxiliary result `finiteA5_residual_sum_identity` in the proof of the bound five for Diophantine D(1) sets in imaginary quadratic integer rings. The formal statement specifies its hypotheses and conclusion; a mathematical prose description remains to be supplied.
-- source:
--   D1Bound5/FiniteA5Residual.lean, lines 16-26, SHA-256 aacea9c984d7c0793efb3e0fb010298c873647590756039753d3e4dc2fc1133c. Project: https://github.com/tomislav-math/d1-bound5-lean

import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.PartialFractions
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Sym.Basic
import Mathlib.Data.Sym.Card
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Polynomial
import Mathlib.RingTheory.Binomial
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Definitions.hex_34.hex_6e.Def_D1Bound5_BennettTwoIntegralEntries_Definitions
import Definitions.hex_fc.hex_04.Def_D1Bound5_FiniteA5Matrix_Definitions
import Definitions.hex_b1.hex_39.Def_D1Bound5_FiniteA5Residual_Definitions
import Definitions.hex_e6.hex_42.Def_D1Bound5_FiniteUnequalEntry_Definitions

section
namespace D1Bound5





theorem _root_.D1Bound5.finiteA5_residual_sum_identity (x y c : ℂ)
    (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y) (i : Fin 3) :
    4*finiteA5RowFactor x y i*finiteA5Residual x y c i =
      ∑ j, finiteUnequalClearedEntry x y c 5 4 i j*
        (1+bennettTwoNodes x y j*(x*y*c)⁻¹)^(1/2 : ℂ) := by sorry









end D1Bound5
end
