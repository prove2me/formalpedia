-- Prove2me | solution 1 for CVQKD.Invariant.fixed_polynomial_generated
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:22:55.936401+00:00
-- url     : https://prove2.me/submissions/d7af9804-55a2-4d17-b5e5-3c0b85ed4ea9

import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_76.hex_de.Def_CVQKD_Fock_Gram
import Definitions.hex_55.hex_df.Def_CVQKD_Invariant_Configurations
import Definitions.hex_be.hex_16.Def_CVQKD_Invariant_Definitions
import Definitions.hex_33.hex_bc.Def_CVQKD_Invariant_OrbitChart
import Definitions.hex_62.hex_0d.Def_CVQKD_Invariant_PairAlgebra
import Definitions.hex_89.hex_c8.Def_CVQKD_Invariant_PolynomialGeneration
import Theorems.hex_a0.hex_74.Thm_CVQKD_Invariant_eval_pairEmbedding
import Theorems.hex_34.hex_e2.Thm_CVQKD_Invariant_eval_pairRetraction
import Theorems.hex_e5.hex_62.Thm_CVQKD_Invariant_fixed_polynomial_on_chart
import Theorems.hex_95.hex_48.Thm_CVQKD_Invariant_polynomial_eq_of_nonzero_locus

noncomputable section

section
set_option backward.isDefEq.respectTransparency false

open scoped BigOperators Classical
namespace CVQKD.Invariant
open CVQKD.Fock CVQKD.Resolution Matrix MvPolynomial

private theorem eval_orbitChartPolynomial (n : ℕ) (hn : 2 ≤ n) (C D : Columns n) :
    eval (configuration n C D) (orbitChartPolynomial n hn) =
      (topChart n hn C).det * (C.transpose * D).det := by
  simp only [orbitChartPolynomial, map_mul, RingHom.map_det]
  congr 1
  · congr 1
    ext i j
    simp [configuration, topChart]
  · congr 1
    ext i j
    simp [pairPolynomial, configuration, Matrix.mul_apply, Matrix.transpose_apply]

private theorem orbitChartPolynomial_ne_zero (n : ℕ) (hn : 2 ≤ n) :
    orbitChartPolynomial n hn ≠ 0 := by
  intro h
  have hv := eval_orbitChartPolynomial n hn (canonicalColumns n) (canonicalColumns n)
  rw [h, map_zero, topChart_canonical n hn, canonicalColumns_transpose_mul n hn,
    Matrix.det_one, mul_one] at hv
  exact zero_ne_one hv
end CVQKD.Invariant
end

set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Classical
open CVQKD
open CVQKD.Invariant
open CVQKD.Fock CVQKD.Resolution Matrix MvPolynomial

theorem solution (n : ℕ) (hn : 2 ≤ n)
    (p : MvPolynomial (PhysicalModes n) ℂ)
    (hp : ∀ U : ModeUnitary n, linearSubstitution (passiveMatrix n U) p = p) :
    p = pairEmbedding n (pairRetraction n p) := by
  apply polynomial_eq_of_nonzero_locus p (pairEmbedding n (pairRetraction n p))
    (orbitChartPolynomial n hn) (orbitChartPolynomial_ne_zero n hn)
  intro x hx
  let C : Columns n := fun r i => x (Sum.inl (r,i))
  let D : Columns n := fun r j => x (Sum.inr (r,j))
  have hxCD : x = configuration n C D := by ext (ri | rj) <;> rfl
  rw [hxCD] at hx ⊢
  rw [eval_orbitChartPolynomial] at hx
  have ha : IsUnit (topChart n hn C) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (mul_ne_zero_iff.mp hx).1)
  have hM : IsUnit (C.transpose * D) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (mul_ne_zero_iff.mp hx).2)
  rw [eval_pairEmbedding, eval_pairRetraction]
  exact fixed_polynomial_on_chart n hn p hp C D ha hM
