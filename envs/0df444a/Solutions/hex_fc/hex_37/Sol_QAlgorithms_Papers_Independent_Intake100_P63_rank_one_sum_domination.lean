-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intake100.P63.rank_one_sum_domination
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:07:33.836907+00:00
-- url     : https://prove2.me/submissions/78ce8256-44ec-48ef-a102-c4105fbc953e

import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false
open scoped BigOperators ComplexOrder

private def outer {I : Type*} (v : I → ℂ) : Matrix I I ℂ :=
  Matrix.vecMulVec v (star v)

private theorem outer_identity {I K : Type*} [Fintype K] (v : K → I → ℂ) :
    (Fintype.card K : ℂ) • (∑ k, outer (v k)) - outer (∑ k, v k) =
      (1 / 2 : ℝ) • (∑ k, ∑ l, outer (v k - v l)) := by
  classical
  ext i j
  simp only [outer, Matrix.vecMulVec_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.sum_apply, Finset.sum_apply, Pi.sub_apply, Pi.star_apply, star_sub, star_sum,
    sub_mul, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_const, nsmul_eq_mul,
    Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  simp only [← Finset.mul_sum, ← Finset.sum_mul]
  simp only [Finset.sum_const, nsmul_eq_mul, Fintype.card]
  ring

theorem solution {I K : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    [Fintype K] (v : K → EuclideanSpace ℂ I) :
    ((Fintype.card K : ℂ) •
        (∑ k, Matrix.vecMulVec (fun i => v k i) (fun j => star (v k j))) -
      Matrix.vecMulVec (fun i => (∑ k, v k) i)
        (fun j => star ((∑ k, v k) j))).PosSemidef := by
  classical
  have h := outer_identity (fun k i => v k i)
  have hp : (∑ k, ∑ l, outer ((fun i => v k i) - (fun i => v l i))).PosSemidef := by
    apply Matrix.posSemidef_sum
    intro k _
    apply Matrix.posSemidef_sum
    intro l _
    exact Matrix.posSemidef_vecMulVec_self_star _
  have hpp := hp.smul (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  rw [← h] at hpp
  convert hpp using 1 <;> ext i j <;>
    simp only [outer, WithLp.ofLp_sum, Finset.sum_apply, Matrix.sum_apply,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply]

#print axioms solution
