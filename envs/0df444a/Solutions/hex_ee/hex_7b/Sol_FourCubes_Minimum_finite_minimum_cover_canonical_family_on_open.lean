-- Prove2me | solution 1 for FourCubes.Minimum.finite_minimum_cover_canonical_family_on_open
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T23:07:45.388612+00:00
-- url     : https://prove2.me/submissions/9ba5d6be-9b99-423b-928e-7e5fe5ba5f66

import Mathlib.Algebra.Divisibility.Units
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Prime.Int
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
import Definitions.hex_35.hex_bf.Def_FourCubesMinimum_FourCubes_MinimumTestFamily
import Definitions.hex_c3.hex_ca.Def_FourCubesMinimum_FourCubes_MinimumCoverGcd
import Definitions.hex_67.hex_07.Def_FourCubesMinimum_FourCubes_MinimumGcdNormalization
import Theorems.hex_8b.hex_f6.Thm_FourCubes_Minimum_finite_minimum_cover_rational_gcd_family_on_open
import Theorems.hex_eb.hex_10.Thm_FourCubes_Minimum_minimum_test_gcd_scalar

set_option autoImplicit false


section

namespace FourCubes.Minimum

open MvPolynomial



section FractionCoefficients

variable {R K σ : Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]





end FractionCoefficients





private theorem eval_mapped_point {R K σ : Type*} [CommRing R] [CommRing K]
    (f : R →+* K) (s : σ → R) (p : MvPolynomial σ R) :
    eval (f ∘ s) (map f p) = f (eval s p) :=
  (eval_map f _ _).trans (eval₂_comp f s p).symm

set_option maxHeartbeats 500000 in
/-- Normalize the finite family from §5.1 to the actual eleven test
table entries, and split each entry in the rational basis 1, ω. -/
theorem _root_.solution {σ : Type*}
    (q : Quadruple (MvPolynomial σ p2m_FourCubes_MinimumGcdNormalization_E)) (hq : q.cubeSum = 0) :
    ∃ family : Finset (Fin 11 → Bool → MvPolynomial σ ℚ),
      ∀ (t : σ → ℤ) (s : TestVariable → p2m_FourCubes_MinimumGcdNormalization_E),
        MinimumTestPrimitive (minimumTestH.map (eval s)) →
        (∀ r : Fin 11, (minimumSelectPair QuadraticAlgebra.omega (minimumGcdRow r)
          (minimumTestH.map (eval s))).1 ≠ 0) →
        (q.map (eval fun i => (t i : p2m_FourCubes_MinimumGcdNormalization_E)) = minimumTestH.map (eval s) ∨
          q.map (eval fun i => (t i : p2m_FourCubes_MinimumGcdNormalization_E)) = (minimumTestH.map (eval s)).scale (-1)) →
        ∃ P ∈ family, ∀ r,
          let z := minimumRationalEmbedding
            ((minimumTestCanonicalGcd (algebraMap p2m_FourCubes_MinimumGcdNormalization_E TestField) r).eval (algebraMap p2m_FourCubes_MinimumGcdNormalization_E TestField ∘ s))
          (P r false).eval (fun i => (t i : ℚ)) = z.re ∧
            (P r true).eval (fun i => (t i : ℚ)) = z.im := by
  classical
  let f := algebraMap p2m_FourCubes_MinimumGcdNormalization_E TestField
  choose c hc hcanon using fun r => minimum_test_gcd_scalar (K := TestField) r
  obtain ⟨family,hfamily⟩ := finite_minimum_cover_rational_gcd_family_on_open q hq
  let u (r : Fin 11) := minimumRationalEmbedding (c r)⁻¹
  let normalize (P : Fin 11 → Bool → MvPolynomial σ ℚ) (r : Fin 11) :
      Bool → MvPolynomial σ ℚ
    | false => C (u r).re * P r false - C (u r).im * P r true
    | true => C (u r).re * P r true + C (u r).im * P r false - C (u r).im * P r true
  refine ⟨family.image normalize, fun t s hs ho hh => ?_⟩
  obtain ⟨P,hP,hE⟩ := hfamily t s hs ho hh
  refine ⟨normalize P, Finset.mem_image_of_mem _ hP, fun r => ?_⟩
  let z := minimumRationalEmbedding (eval (f ∘ s) (minimumTestCanonicalGcd f r))
  let raw := minimumRationalEmbedding (f (eval s (minimumSelectedGcd minimumTestH r)))
  have hraw : raw = minimumRationalEmbedding (c r) * z := by
    unfold raw z
    rw [← eval_mapped_point, hcanon r, map_mul, eval_C, map_mul]
  have hz : u r*raw = z := by
    dsimp only [u]
    rw [hraw, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (hc r), map_one, one_mul]
  have hre := hE r false
  have him := hE r true
  change (P r false).eval (fun i => (t i : ℚ)) = ((eval s (minimumSelectedGcd minimumTestH r)).re : ℚ) at hre
  change (P r true).eval (fun i => (t i : ℚ)) = ((eval s (minimumSelectedGcd minimumTestH r)).im : ℚ) at him
  have hRe : (P r false).eval (fun i => (t i : ℚ)) = raw.re := by
    simpa only [raw, f, minimumRationalEmbedding_integral] using hre
  have hIm : (P r true).eval (fun i => (t i : ℚ)) = raw.im := by
    simpa only [raw, f, minimumRationalEmbedding_integral] using him
  have hzRe : (u r).re*raw.re - (u r).im*raw.im = z.re := by
    simpa only [QuadraticAlgebra.re_mul, neg_one_mul, neg_mul, one_mul, sub_eq_add_neg] using congrArg QuadraticAlgebra.re hz
  have hzIm : (u r).re*raw.im + (u r).im*raw.re - (u r).im*raw.im = z.im := by
    simpa only [QuadraticAlgebra.im_mul, neg_one_mul, neg_mul, one_mul, sub_eq_add_neg] using congrArg QuadraticAlgebra.im hz
  change (normalize P r false).eval (fun i => (t i : ℚ)) = z.re ∧
    (normalize P r true).eval (fun i => (t i : ℚ)) = z.im
  constructor
  · simpa only [normalize, map_sub, map_mul, eval_C, hRe, hIm] using hzRe
  · simpa only [normalize, map_sub, map_add, map_mul, eval_C, hRe, hIm] using hzIm







end FourCubes.Minimum

end
