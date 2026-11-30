-- Prove2me | Theorems.hex_3e.hex_3c.Thm_D1Bound5_finiteA3_residue_identity
-- name    : D1Bound5.finiteA3_residue_identity
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T01:32:37.614121+00:00
-- url     : https://prove2.me/theorems/3e3c9cda-7674-4731-a9d5-d7fb1707d265
-- title:
--   Finite A3 residue identity
-- statement:
--   Every actual integral A3 entry equals its unequal-pole residue. The finite sums, row factors and common divisor g are all verified here.
-- source:
--   D1Bound5/FiniteA3ResidueIdentity.lean, lines 9-46, SHA-256 e129f2677a7718b991389d589dade66a184b0cac7b2a3d28b98907bc028d2bec. Project: https://github.com/tomislav-math/d1-bound5-lean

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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Definitions.hex_01.hex_fa.Def_D1Bound5_FiniteA3Matrix_Definitions
import Definitions.hex_e6.hex_42.Def_D1Bound5_FiniteUnequalEntry_Definitions

section
namespace D1Bound5
variable {F : Type*} [Field F] [CharZero F]

set_option maxHeartbeats 12000000 in

theorem _root_.D1Bound5.finiteA3_residue_identity (x y c : F)
    (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y) (i j : Fin 3) :
    finiteUnequalClearedEntry x y c 3 2 i j =
      4*finiteA3RowFactor x y i*finiteA3Matrix x y c i j := by sorry

end D1Bound5
end
