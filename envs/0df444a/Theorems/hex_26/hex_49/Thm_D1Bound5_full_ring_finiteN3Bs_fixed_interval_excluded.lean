-- Prove2me | Theorems.hex_26.hex_49.Thm_D1Bound5_full_ring_finiteN3Bs_fixed_interval_excluded
-- name    : D1Bound5.full_ring_finiteN3Bs_fixed_interval_excluded
-- status  : Proved
-- author  : @tp
-- created : 2026-10-23T23:27:52.448049+00:00
-- url     : https://prove2.me/theorems/26491c30-18d5-4c03-a9ab-0ec3fc78626a
-- title:
--   Full ring finite N3Bs fixed interval excluded
-- statement:
--   The actual fixed-table N3bs interval. The numerator B⁸ in the upper endpoint is retained, as required by the next overlap in the manuscript.
-- source:
--   D1Bound5/OneSmallN3BsFixedInterval.lean, lines 32-113, SHA-256 0196c88abfba5c03105d2fe7997c92d149d17c8847cc6f9dd96363a0c099aa6c. Project: https://github.com/tomislav-math/d1-bound5-lean

import Lean.Elab.Tactic.Omega
import Lean.Util.CollectAxioms
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Group.Int.Units
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Polynomial.PartialFractions
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.Sqrt
import Mathlib.Data.List.Range
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sym.Basic
import Mathlib.Data.Sym.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.Polynomial
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.RingTheory.Binomial
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Definitions.hex_ae.hex_c7.Def_D1Bound5_Coordinates_Definitions
import Definitions.hex_c4.hex_5f.Def_D1Bound5_IsD1
import Definitions.hex_89.hex_00.Def_D1Bound5_OneSmallCutoffArithmetic_Definitions_001
import Definitions.hex_2b.hex_58.Def_D1Bound5_OneSmallCutoffArithmetic_Definitions_002
import Definitions.hex_01.hex_93.Def_D1Bound5_OneSmallRows_Definitions
import Definitions.hex_98.hex_91.Def_D1Bound5_SmallExtensionSymmetry_Definitions

section
open scoped NumberField
open Module

namespace D1Bound5
open QuadInt




theorem _root_.D1Bound5.full_ring_finiteN3Bs_fixed_interval_excluded
    {K : Type*} [Field K] [NumberField K] [NumberField.IsTotallyComplex K]
    (hK : finrank ℚ K = 2) (phi : K →+* ℂ)
    {U : Finset (𝓞 K)} (hU : IsD1 U) (b s c d : 𝓞 K)
    (hbU : b ∈ U) (hsU : s ∈ U) (hcU : c ∈ U) (hdU : d ∈ U)
    (hbs : b ≠ s) (hbc : b ≠ c) (hsc : s ≠ c)
    (hbd : b ≠ d) (hsd : s ≠ d) (hcd : c ≠ d)
    (hBS : ‖phi (b : K)‖ ≤ ‖phi (s : K)‖)
    (hC1000 : 1000 ≤ ‖phi (c : K)‖)
    (hCS : 200*‖phi (s : K)‖ ≤ ‖phi (c : K)‖)
    (hCD : ‖phi (c : K)‖ ≤ ‖phi (d : K)‖)
    (r : OneSmallCutoffRow) (hr : r ∈ oneSmallCutoffRows)
    (e : QuadInt r.triple.tau r.triple.nu ≃+* 𝓞 K)
    (sgn conj : Bool)
    (hb : smallExtensionSymmetry sgn conj (e.symm b) = r.triple.anchorB)
    (hs : smallExtensionSymmetry sgn conj (e.symm s) = r.triple.anchorS)
    (hleft : 4*(r.Mbs : ℝ)^2*‖phi (s : K)‖^14*‖phi (c : K)‖^7/
      (1-1/4000 : ℝ) ≤ ‖phi (d : K)‖)
    (hright : ‖phi (d : K)‖ ≤ ‖phi (b : K)‖^8*‖phi (c : K)‖^11/
      (4*(r.Rbs : ℝ)^2*‖phi (s : K)‖^6*(1+1/4000 : ℝ))) : False := by sorry

end D1Bound5
end
