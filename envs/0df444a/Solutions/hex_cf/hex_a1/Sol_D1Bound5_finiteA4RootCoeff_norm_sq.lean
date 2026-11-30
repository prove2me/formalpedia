-- Prove2me | solution 1 for D1Bound5.finiteA4RootCoeff_norm_sq
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T01:23:58.184595+00:00
-- url     : https://prove2.me/submissions/0fce90fe-1d7d-4beb-bef3-b07e64504605

import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Int.Units
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.Sqrt
import Mathlib.Data.List.Range
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.Tactic
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Definitions.hex_ae.hex_c7.Def_D1Bound5_Coordinates_Definitions
import Definitions.hex_88.hex_b2.Def_D1Bound5_FiniteA4Coefficients_Definitions
import Definitions.hex_98.hex_62.Def_D1Bound5_FiniteHomogeneousTwo_Definitions
import Definitions.hex_98.hex_91.Def_D1Bound5_SmallExtensionSymmetry_Definitions
import Theorems.hex_ca.hex_d6.Thm_D1Bound5_finiteFixedHomogeneous_map
import Theorems.hex_71.hex_3b.Thm_D1Bound5_finiteFixedHomogeneous_neg
import Theorems.hex_87.hex_e1.Thm_D1Bound5_finiteFixedHomogeneous_star
import Theorems.hex_9e.hex_2c.Thm_D1Bound5_norm_sq_full_ring_equiv

section
open scoped NumberField
open Module

namespace D1Bound5
open QuadInt





theorem finiteA4RootCoeff_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (x y : R) (i : Fin 3) (j : Fin 2) (ell : Fin 5) :
    f (finiteA4RootCoeff x y i j ell) = finiteA4RootCoeff (f x) (f y) i j ell := by
  fin_cases ell <;> simp [finiteA4RootCoeff,finiteFixedHomogeneous_map]

theorem finiteA4RootCoeff_symmetry_norm {tau nu : ℤ}
    (sgn conj : Bool) (x y : QuadInt tau nu) (i : Fin 3) (j : Fin 2) (ell : Fin 5) :
    (finiteA4RootCoeff (smallExtensionSymmetry sgn conj x)
      (smallExtensionSymmetry sgn conj y) i j ell).norm =
      (finiteA4RootCoeff x y i j ell).norm := by
  cases sgn <;> cases conj <;> fin_cases ell
  all_goals
    simp [smallExtensionSymmetry,finiteA4RootCoeff,finiteFixedHomogeneous_neg,
      finiteFixedHomogeneous_star,QuadraticAlgebra.norm_star,QuadraticAlgebra.norm_neg]

theorem _root_.solution
    {K : Type*} [Field K] [NumberField K] [NumberField.IsTotallyComplex K]
    (phi : K →+* ℂ) {tau nu : ℤ} (e : QuadInt tau nu ≃+* 𝓞 K)
    (sgn conj : Bool) (x y : 𝓞 K) (i : Fin 3) (j : Fin 2) (ell : Fin 5) :
    ‖finiteA4RootCoeff (phi (x : K)) (phi (y : K)) i j ell‖^2 =
      ((finiteA4RootCoeff
        (smallExtensionSymmetry sgn conj (e.symm x))
        (smallExtensionSymmetry sgn conj (e.symm y)) i j ell).norm : ℝ) := by
  let f : 𝓞 K →+* ℂ := phi.comp (algebraMap (𝓞 K) K)
  have h := norm_sq_full_ring_equiv e phi
    (finiteA4RootCoeff (e.symm x) (e.symm y) i j ell)
  have he : e (finiteA4RootCoeff (e.symm x) (e.symm y) i j ell) =
      finiteA4RootCoeff x y i j ell := by
    have he' := finiteA4RootCoeff_map e.toRingHom (e.symm x) (e.symm y) i j ell
    change e (finiteA4RootCoeff (e.symm x) (e.symm y) i j ell) =
      finiteA4RootCoeff (e (e.symm x)) (e (e.symm y)) i j ell at he'
    simpa only [RingEquiv.apply_symm_apply] using he'
  have hf := finiteA4RootCoeff_map f x y i j ell
  have hnorm : ‖finiteA4RootCoeff (f x) (f y) i j ell‖^2 =
      ((finiteA4RootCoeff (e.symm x) (e.symm y) i j ell).norm : ℝ) := by
    rw [←hf]
    change ‖phi ((finiteA4RootCoeff x y i j ell : 𝓞 K) : K)‖^2 =
      ((finiteA4RootCoeff (e.symm x) (e.symm y) i j ell).norm : ℝ)
    simpa only [he] using h
  rw [finiteA4RootCoeff_symmetry_norm]
  exact hnorm





end D1Bound5
end
