-- Prove2me | solution 1 for D1Bound5.finiteN3_root_coeff_sum
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T00:44:43.802617+00:00
-- url     : https://prove2.me/submissions/0a669ac4-8156-4519-bf8a-7c77c02007e2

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
import Definitions.hex_98.hex_62.Def_D1Bound5_FiniteHomogeneousTwo_Definitions
import Definitions.hex_8a.hex_db.Def_D1Bound5_FiniteN3FixedHeight_Definitions
import Definitions.hex_0b.hex_70.Def_D1Bound5_FiniteN3Height_Definitions
import Definitions.hex_52.hex_36.Def_D1Bound5_FiniteN3Matrix_Definitions
import Theorems.hex_4a.hex_16.Thm_D1Bound5_finiteN3_root_coeff_decomposition

section
open scoped NumberField
open Module

namespace D1Bound5
open QuadInt



theorem _root_.solution {R : Type*} [CommRing R]
    (x y c : R) (i : Fin 3) (j : Fin 2) :
    ![finiteN3Left x y c i,finiteN3Right x y c i] j =
      ∑ ell : Fin 4, finiteN3FixedPolynomial x y i j ell*c^(ell : ℕ) := by
  rw [finiteN3_root_coeff_decomposition]
  simp [finiteN3FixedPolynomial,Fin.sum_univ_succ]
  <;> ring
















end D1Bound5
end
