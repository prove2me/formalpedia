-- Prove2me | solution 1 for FourCubes.Minimum.minimum_rational_pair_norms
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T23:03:06.352302+00:00
-- url     : https://prove2.me/submissions/a98fd30e-a515-451a-88d2-382b8bf479b4

import Mathlib.Algebra.Divisibility.Units
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.Prime.Int
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Order.PiLex
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.UniqueFactorizationDomain.Defs
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Definitions.hex_bd.hex_85.Def_FourCubesMinimum_FourCubes_Forward
import Definitions.hex_95.hex_8a.Def_FourCubesMinimum_FourCubes_CommonFactor
import Definitions.hex_f4.hex_1e.Def_FourCubesMinimum_FourCubes_MinimumCotangent
import Definitions.hex_af.hex_8a.Def_FourCubesMinimum_FourCubes_Ordered
import Definitions.hex_04.hex_ee.Def_FourCubesMinimum_FourCubes_EisensteinNorm
import Definitions.hex_a8.hex_87.Def_FourCubesMinimum_FourCubes_MinimumIntersection
import Definitions.hex_9c.hex_5d.Def_FourCubesMinimum_FourCubes_MinimumGradedSquare
import Definitions.hex_03.hex_4f.Def_FourCubesMinimum_FourCubes_MinimumArithmetic
import Definitions.hex_6d.hex_d5.Def_FourCubesMinimum_FourCubes_MinimumGcdTable
import Definitions.hex_39.hex_41.Def_FourCubesMinimum_FourCubes_MinimumPairSumContent
import Definitions.hex_35.hex_bf.Def_FourCubesMinimum_FourCubes_MinimumTestFamily
import Definitions.hex_c3.hex_ca.Def_FourCubesMinimum_FourCubes_MinimumCoverGcd
import Definitions.hex_67.hex_07.Def_FourCubesMinimum_FourCubes_MinimumGcdNormalization
import Definitions.hex_dd.hex_a4.Def_FourCubesMinimum_FourCubes_MinimumPolynomialNorm
import Definitions.hex_30.hex_c7.Def_FourCubesMinimum_FourCubes_MinimumContent
import Theorems.hex_31.hex_84.Thm_FourCubes_Minimum_pair_sum_gcd_product
import Theorems.hex_3b.hex_c7.Thm_FourCubes_Minimum_reduced_pair_sum_rational_norm

set_option autoImplicit false


section

namespace FourCubes.Minimum

variable {R : Type*} [CommRing R] [GCDMonoid R]





variable [IsDomain R]







/-- The §5.2 gcd product in a rational polynomial ring, with its nonzero
rational scalar made explicit. -/
private theorem rational_pair_sum_gcd_product {σ : Type*} (x a b c : MvPolynomial σ ℚ)
    (hcube : x^3+a^3+b^3+c^3 = 0)
    (hprim : ∀ p : MvPolynomial σ ℚ, Prime p → p ∣ x → p ∣ a → p ∣ b → ¬ p ∣ c)
    (hs : x+a+b+c ≠ 0) :
    let s := x+a+b+c
    ∃ c₀ : ℚ, c₀ ≠ 0 ∧
      rationalPairSumGcd (x+a) s * rationalPairSumGcd (x+b) s *
        rationalPairSumGcd (x+c) s = MvPolynomial.C c₀ * s := by
  letI : GCDMonoid (MvPolynomial σ ℚ) := UniqueFactorizationMonoid.toGCDMonoid _
  have hthree : IsUnit (3 : MvPolynomial σ ℚ) := by
    rw [← map_ofNat MvPolynomial.C]
    exact (show IsUnit (3 : ℚ) from (by norm_num : (3 : ℚ) ≠ 0).isUnit).map MvPolynomial.C
  obtain ⟨u, hu⟩ := (pair_sum_gcd_product hthree x a b c hcube hprim hs).symm
  obtain ⟨c₀, hc, he⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp u.isUnit
  refine ⟨c₀, hc.ne_zero, ?_⟩
  rw [he, mul_comm] at hu
  exact hu.symm





end FourCubes.Minimum

end

section


namespace FourCubes.Minimum

open MvPolynomial











private theorem minimum_reduced_pair_norm {σ : Type*} (x y z w : MvPolynomial σ ℚ)
    (hcube : x^3+y^3+z^3+w^3 = 0) (hleft : x+y ≠ 0) (hright : z+w ≠ 0) :
    ∃ U : MvPolynomial σ ℚ,
      x+y = rationalPairSumGcd (x+y) (x+y+z+w)*U ∧
      ∃ k : ℚ, k ≠ 0 ∧ ∃ A B : MvPolynomial σ ℚ, U = C k * (A^2-A*B+B^2) := by
  letI : GCDMonoid (MvPolynomial σ ℚ) := UniqueFactorizationMonoid.toGCDMonoid _
  let g := rationalPairSumGcd (x+y) (x+y+z+w)
  obtain ⟨a,b,hA,hS,hab⟩ := extract_gcd (x+y) (x+y+z+w)
  change x+y = g*a at hA
  change x+y+z+w = g*b at hS
  let c := a-b
  have hC : z+w = -(g*c) := by dsimp only [c]; linear_combination hS - hA
  have hg : g ≠ 0 := fun h => hleft (by rw [hA,h,zero_mul])
  have ha : a ≠ 0 := fun h => hleft (by rw [hA,h,mul_zero])
  have hc : c ≠ 0 := fun h => hright (by rw [hC,h,mul_zero,neg_zero])
  have hrel : IsRelPrime a c := by
    intro p hp hq
    exact
    (gcd_isUnit_iff_isRelPrime.mp hab) hp (by
      rw [show b = a-c from by dsimp only [c]; ring]
      exact dvd_sub hp hq)
  exact ⟨a,hA,reduced_pair_sum_rational_norm hg ha hc hrel hcube hA hC⟩

/-- Pair sums of a rationally primitive cubic tuple give the three
reduced norm quotients and the product of their gcds. -/
theorem _root_.solution {σ : Type*} (v : Quadruple (MvPolynomial σ ℚ))
    (hcube : v.cubeSum = 0)
    (hprim : ∀ p : MvPolynomial σ ℚ, p ∣ v.x → p ∣ v.y → p ∣ v.z → p ∣ v.w → IsUnit p)
    (hs : minimumTotalSum v ≠ 0)
    (hL : ∀ j, minimumLeftPairSum v j ≠ 0) (hR : ∀ j, minimumRightPairSum v j ≠ 0) :
    ∃ (G U A B : Fin 3 → MvPolynomial σ ℚ) (k : Fin 3 → ℚ) (c : ℚ),
      (∀ j, k j ≠ 0) ∧ c ≠ 0 ∧
      (∀ j, minimumLeftPairSum v j = G j*U j) ∧
      (∀ j, U j = C (k j)*((A j)^2-A j*B j+(B j)^2)) ∧
      ∏ j, G j = C c * minimumTotalSum v := by
  let G (j : Fin 3) := rationalPairSumGcd (minimumLeftPairSum v j) (minimumTotalSum v)
  have hCube : v.x^3+v.y^3+v.z^3+v.w^3 = 0 := hcube
  have hnorm (j : Fin 3) : ∃ U : MvPolynomial σ ℚ,
      minimumLeftPairSum v j = G j*U ∧
      ∃ k : ℚ, k ≠ 0 ∧ ∃ A B : MvPolynomial σ ℚ, U = C k * (A^2-A*B+B^2) := by
    fin_cases j
    · exact minimum_reduced_pair_norm v.x v.y v.z v.w hCube (hL 0) (hR 0)
    · have h := minimum_reduced_pair_norm v.x v.z v.y v.w (by linear_combination hCube) (hL 1) (hR 1)
      simpa [G, minimumLeftPairSum, minimumTotalSum,
        show v.x+v.z+v.y+v.w = v.x+v.y+v.z+v.w by ring] using h
    · have h := minimum_reduced_pair_norm v.x v.w v.y v.z (by linear_combination hCube) (hL 2) (hR 2)
      simpa [G, minimumLeftPairSum, minimumTotalSum,
        show v.x+v.w+v.y+v.z = v.x+v.y+v.z+v.w by ring] using h
  choose U hU k hk A B hAB using hnorm
  obtain ⟨c,hc,hProd⟩ := rational_pair_sum_gcd_product v.x v.y v.z v.w hCube
    (fun p hp hx hy hz hw => hp.not_unit (hprim p hx hy hz hw)) hs
  refine ⟨G,U,A,B,k,c,hk,hc,hU,hAB,?_⟩
  simpa [G, Fin.prod_univ_three, minimumLeftPairSum, minimumTotalSum]
    using hProd

























end FourCubes.Minimum

end
