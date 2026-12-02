-- Prove2me | solution 1 for HodgeComputer.CycleQ2.normalChart_equation_scales_quadratically
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-01T13:45:27.484902+00:00
-- url     : https://prove2.me/submissions/5df922fe-7bce-483d-a991-e9a8b69eca29

import Definitions.hex_ae.hex_65.Def_HodgeComputerCycleQ2
import Definitions.hex_90.hex_da.Def_HodgeComputerNormalChart
import Definitions.hex_06.hex_fd.Def_HodgeComputerCycleQ2SparseSource
import Definitions.hex_52.hex_04.Def_HodgeComputerCycleQ2ChartDivergence
import Definitions.hex_84.hex_5c.Def_HodgeComputerCycleQ2GradedLinear
import Definitions.hex_b2.hex_73.Def_HodgeComputerCycleQ2Character
import Definitions.hex_b1.hex_49.Def_HodgeComputerCycleQ2NumeratorCharacter

set_option autoImplicit false
set_option allowUnsafeReducibility true
noncomputable section
open HodgeComputer HodgeComputer.CycleQ2 MvPolynomial
open scoped BigOperators

/-!
# The normal-chart equation is a quadratic form in `(S, W)`

The parent's equation

    chartDivergence(S,W) - F^2 * Q = - S^2 * sparseSource

is *quadratic* in the joint variables `(S, W)`: `chartDivergence` is bilinear in
`(S, W)` and the source term `S^2 * sparseSource` is quadratic in `S`.  This file
proves the homogeneity statement that makes this visible.

Why it matters for the parent `normalChart_character_zero_degree_three`.  Writing
`S = sum_i c_i m_i` over the ten degree-three character-zero monomials, the parent's
reduced system is

    M(c) u = b(c) ,   M(c) = sum_i c_i M_i ,   b(c) = sum_{i<=j} a_ij B_ij ,

with `a_ii = c_i^2` and `a_ij = 2 c_i c_j`.  The source term is therefore quadratic in
the coefficients `c`, and so is the obstruction produced by any single dual
functional: `lambda (S^2 * sparseSource)` is a homogeneous quadratic form in `c`.
Over `C` such a form vanishes on a nontrivial cone, so no single `lambda` can rule out
all denominators at once -- the parent's feasible set is a hypersurface, not a point.
-/

attribute [reducible] HodgeComputer.CycleQ2.n

namespace CycleQ2Scale

/-! ### The summands of `chartDivergence`, verbatim -/

/-- The `j`-th summand of `chartDivergence`, transcribed verbatim. -/
noncomputable def summand (S : AmbientPoly 5) (W : Fin 5 → AmbientPoly 5) (j : Fin 5) :
    AmbientPoly 5 :=
  NormalChart.normal (F : AmbientPoly 5) ^ 2 * S * MvPolynomial.pderiv j.succ (W j) -
    NormalChart.normal (F : AmbientPoly 5) * S * MvPolynomial.pderiv j.succ (F : AmbientPoly 5) *
      MvPolynomial.pderiv (0 : Fin 6) (W j) +
    (MvPolynomial.pderiv j.succ (F : AmbientPoly 5) *
        (S * MvPolynomial.pderiv (0 : Fin 6) (NormalChart.normal (F : AmbientPoly 5)) +
          NormalChart.normal (F : AmbientPoly 5) * MvPolynomial.pderiv (0 : Fin 6) S) -
      NormalChart.normal (F : AmbientPoly 5) *
        (S * MvPolynomial.pderiv j.succ (NormalChart.normal (F : AmbientPoly 5)) +
          NormalChart.normal (F : AmbientPoly 5) * MvPolynomial.pderiv j.succ S)) * (W j)

lemma chartDivergence_eq_sum (S : AmbientPoly n) (W : Fin 5 → AmbientPoly n) :
    chartDivergence S W = ∑ j : Fin 5, summand (S : AmbientPoly 5) (fun j => W j) j := by
  rfl

/-! ### `pderiv` is `C`-linear -/

lemma pderiv_add (i : Fin 6) (f g : AmbientPoly 5) :
    MvPolynomial.pderiv i (f + g) = MvPolynomial.pderiv i f + MvPolynomial.pderiv i g :=
  (MvPolynomial.pderiv i).map_add f g

lemma pderiv_smul (i : Fin 6) (c : ℂ) (f : AmbientPoly 5) :
    MvPolynomial.pderiv i (c • f) = c • MvPolynomial.pderiv i f :=
  (MvPolynomial.pderiv i).map_smul c f

/-! ### The summands are linear in `S` and in `W` -/

lemma summand_add_S (S₁ S₂ : AmbientPoly 5) (W : Fin 5 → AmbientPoly 5) (j : Fin 5) :
    summand (S₁ + S₂) W j = summand S₁ W j + summand S₂ W j := by
  simp only [summand]
  rw [pderiv_add (0 : Fin 6) S₁ S₂, pderiv_add j.succ S₁ S₂]
  ring

lemma summand_smul_S (c : ℂ) (S : AmbientPoly 5) (W : Fin 5 → AmbientPoly 5) (j : Fin 5) :
    summand (c • S) W j = c • summand S W j := by
  simp only [summand]
  rw [pderiv_smul (0 : Fin 6) c S, pderiv_smul j.succ c S]
  simp only [MvPolynomial.smul_eq_C_mul]
  ring

lemma summand_add_W (S : AmbientPoly 5) (W₁ W₂ : Fin 5 → AmbientPoly 5) (j : Fin 5) :
    summand S (fun j => W₁ j + W₂ j) j = summand S W₁ j + summand S W₂ j := by
  simp only [summand]
  rw [pderiv_add j.succ (W₁ j) (W₂ j), pderiv_add (0 : Fin 6) (W₁ j) (W₂ j)]
  ring

lemma summand_smul_W (c : ℂ) (S : AmbientPoly 5) (W : Fin 5 → AmbientPoly 5) (j : Fin 5) :
    summand S (fun j => c • W j) j = c • summand S W j := by
  simp only [summand]
  rw [pderiv_smul j.succ c (W j), pderiv_smul (0 : Fin 6) c (W j)]
  simp only [MvPolynomial.smul_eq_C_mul]
  ring

/-! ### `chartDivergence` is bilinear in `(S, W)` -/

lemma chartDivergence_add_S (S₁ S₂ : AmbientPoly 5) (W : Fin 5 → AmbientPoly 5) :
    chartDivergence (S₁ + S₂) W = chartDivergence S₁ W + chartDivergence S₂ W := by
  rw [chartDivergence_eq_sum, chartDivergence_eq_sum, chartDivergence_eq_sum]
  rw [Finset.sum_congr rfl (fun j _ => summand_add_S S₁ S₂ W j)]
  rw [Finset.sum_add_distrib]

lemma chartDivergence_smul_S (c : ℂ) (S : AmbientPoly 5) (W : Fin 5 → AmbientPoly 5) :
    chartDivergence (c • S) W = c • chartDivergence S W := by
  rw [chartDivergence_eq_sum, chartDivergence_eq_sum]
  rw [Finset.sum_congr rfl (fun j _ => summand_smul_S c S W j)]
  simp only [MvPolynomial.smul_eq_C_mul]
  rw [← Finset.mul_sum]

lemma chartDivergence_add_W (S : AmbientPoly 5) (W₁ W₂ : Fin 5 → AmbientPoly 5) :
    chartDivergence S (fun j => W₁ j + W₂ j) = chartDivergence S W₁ + chartDivergence S W₂ := by
  rw [chartDivergence_eq_sum, chartDivergence_eq_sum, chartDivergence_eq_sum]
  rw [Finset.sum_congr rfl (fun j _ => summand_add_W S W₁ W₂ j)]
  rw [Finset.sum_add_distrib]

lemma chartDivergence_smul_W (c : ℂ) (S : AmbientPoly 5) (W : Fin 5 → AmbientPoly 5) :
    chartDivergence S (fun j => c • W j) = c • chartDivergence S W := by
  rw [chartDivergence_eq_sum, chartDivergence_eq_sum]
  rw [Finset.sum_congr rfl (fun j _ => summand_smul_W c S W j)]
  simp only [MvPolynomial.smul_eq_C_mul]
  rw [← Finset.mul_sum]

/-! ### Both sides of the parent's equation are quadratic -/

lemma gradedLinear_eq (S : AmbientPoly n) (W : Fin 5 → AmbientPoly n) (Q : AmbientPoly n) :
    gradedLinear S W Q = chartDivergence S W - (F : AmbientPoly 5) ^ 2 * Q := by
  rfl

/-- Two nested scalar multiplications collapse into one multiplication by `a ^ 2`. -/
lemma smul_smul (a : ℂ) (X : AmbientPoly 5) : a • (a • X) = a ^ 2 • X := by
  have h : a ^ 2 = a * a := by ring
  rw [h, MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul,
    MvPolynomial.smul_eq_C_mul, MvPolynomial.C_mul]
  ring

/-- Multiplication by `a ^ 2` commutes with the product on its right. -/
lemma mul_smul_sq (a : ℂ) (X Y : AmbientPoly 5) : X * (a ^ 2 • Y) = a ^ 2 • (X * Y) := by
  rw [Algebra.mul_smul_comm]

/-- Multiplication by `a ^ 2` distributes over a difference. -/
lemma smul_sub_sq (a : ℂ) (X Y : AmbientPoly 5) :
    a ^ 2 • (X - Y) = a ^ 2 • X - a ^ 2 • Y := by
  have h : a ^ 2 = a * a := by ring
  rw [h, MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul,
    MvPolynomial.smul_eq_C_mul, MvPolynomial.C_mul]
  ring

/-- The square of a scaled polynomial scales quadratically. -/
lemma smul_pow_two (a : ℂ) (X : AmbientPoly 5) : (a • X) ^ 2 = a ^ 2 • X ^ 2 := by
  rw [pow_two, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
  rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul]
  ring

/-- Both sides of the parent's normal-chart equation are homogeneous of degree two in
the joint variables `(S, W)`: scaling `S` by `a`, the numerators `W j` by `a` and the
quotient `Q` by `a^2` scales the left-hand side by `a^2`, and the right-hand side
`-(S^2 * sparseSource)` scales by `a^2` as well. -/
theorem normalChart_equation_scales_quadratically :
    ∀ (a : ℂ) (S : AmbientPoly n) (W : Fin 5 → AmbientPoly n) (Q : AmbientPoly n),
      (gradedLinear (a • S) (fun j => a • W j) (a ^ 2 • Q) = a ^ 2 • gradedLinear S W Q) ∧
      (gradedInhomogeneous (a • S) = a ^ 2 • gradedInhomogeneous S) := by
  intro a S W Q
  constructor
  · have hW : chartDivergence (a • S) (fun j => a • W j)
        = a • chartDivergence (a • S) W := chartDivergence_smul_W a (a • S) W
    have hS : chartDivergence (a • S) W = a • chartDivergence S W :=
      chartDivergence_smul_S a S W
    rw [gradedLinear_eq (a • S) (fun j => a • W j) (a ^ 2 • Q)]
    rw [gradedLinear_eq S W Q]
    rw [hW, hS]
    rw [smul_smul a (chartDivergence S W)]
    rw [mul_smul_sq a ((F : AmbientPoly 5) ^ 2) Q]
    rw [smul_sub_sq a (chartDivergence S W) ((F : AmbientPoly 5) ^ 2 * Q)]
  · simp only [gradedInhomogeneous]
    rw [smul_pow_two a S]
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm]

end CycleQ2Scale

/-! ### The theorem -/

theorem solution :
    ∀ (a : ℂ) (S : AmbientPoly n) (W : Fin 5 → AmbientPoly n) (Q : AmbientPoly n),
      (gradedLinear (a • S) (fun j => a • W j) (a ^ 2 • Q) = a ^ 2 • gradedLinear S W Q) ∧
      (gradedInhomogeneous (a • S) = a ^ 2 • gradedInhomogeneous S) := by
  exact CycleQ2Scale.normalChart_equation_scales_quadratically

#print axioms solution
