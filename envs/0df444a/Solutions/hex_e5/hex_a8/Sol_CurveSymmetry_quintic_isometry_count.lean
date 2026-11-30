-- Prove2me | solution 1 for CurveSymmetry.quintic_isometry_count
-- status  : ACCEPTED   (prove)
-- author  : @carlok
-- created : 2026-10-07T13:08:19.347381+00:00
-- url     : https://prove2.me/submissions/582dfcfd-ab5c-4814-bb16-0fc113439361

-- Solution generated from lean/QuinticExample.lean (curve-symmetry-lean): inlined helpers in
-- their own scopes, then the node renamed to `solution` in its own context.
import Definitions.hex_15.hex_a4.Def_CurveSymmetry_01_RealLoci
import Definitions.hex_26.hex_e6.Def_CurveSymmetry_02_FamilyBasics
import Definitions.hex_2c.hex_10.Def_CurveSymmetry_03_IsometriesAndCharts
import Definitions.hex_2a.hex_5f.Def_CurveSymmetry_04_ProjectiveClosure
import Theorems.hex_31.hex_6f.Thm_CurveSymmetry_family_isometry_card
import Theorems.hex_27.hex_ed.Thm_CurveSymmetry_quintic_locus_eq
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Affine.MazurUlam
import Mathlib.Data.Complex.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine

section
open CurveSymmetry
set_option autoImplicit false
theorem solution :
    Nat.card (isometrySetGroup {z : ℂ | quinticValue z = 0}) = 6 := by
  rw [quintic_locus_eq]
  exact family_isometry_card (by decide) (by
    intro h
    have hi := congrArg Complex.im h
    norm_num at hi) (by simp)
end

#print axioms solution
