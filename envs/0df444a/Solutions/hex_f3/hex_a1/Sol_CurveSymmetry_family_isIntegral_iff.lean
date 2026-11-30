-- Prove2me | solution 1 for CurveSymmetry.family_isIntegral_iff
-- status  : ACCEPTED   (prove)
-- author  : @carlok
-- created : 2026-10-07T12:56:54.386134+00:00
-- url     : https://prove2.me/submissions/4a965e0e-e53b-42fe-a936-febd02b5532f

-- Solution generated from lean/QuadraticIntegralClosure.lean (curve-symmetry-lean): inlined helpers in
-- their own scopes, then the node renamed to `solution` in its own context.
import Definitions.hex_15.hex_a4.Def_CurveSymmetry_01_RealLoci
import Definitions.hex_26.hex_e6.Def_CurveSymmetry_02_FamilyBasics
import Definitions.hex_2c.hex_10.Def_CurveSymmetry_03_IsometriesAndCharts
import Definitions.hex_47.hex_7a.Def_CurveSymmetry_05_FamilyFunctionField
import Definitions.hex_bf.hex_43.Def_CurveSymmetry_06_QuadraticRing
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Affine.MazurUlam
import Mathlib.Data.Complex.Basic
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic

section
open CurveSymmetry
set_option autoImplicit false
open Polynomial
theorem solution {m : ℕ} (hm : 0 < m) {α : ℂ} (ha : α ≠ star α)
    (x : QuadField (familyH m α)) :
    IsIntegral ℂ[X] x ↔ ∃ a b : ℂ[X], x = algebraMap ℂ[X] (QuadField (familyH m α)) a +
      algebraMap ℂ[X] (QuadField (familyH m α)) b *
        AdjoinRoot.root (quadRat (familyH m α)) :=
  quad_isIntegral_iff (familyH m α) (familyH_squarefree_of hm ha) x
end

#print axioms solution
