-- Prove2me | solution 1 for FourCubes.Minimum.finite_minimum_cover_rational_table_on_open
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T23:08:46.730203+00:00
-- url     : https://prove2.me/submissions/aa7536f2-5398-4d15-84f2-843d88bbdc2f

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
import Theorems.hex_db.hex_a0.Thm_FourCubes_Minimum_coordinatePolynomial_eval
import Theorems.hex_ee.hex_7b.Thm_FourCubes_Minimum_finite_minimum_cover_canonical_family_on_open
import Theorems.hex_34.hex_7a.Thm_FourCubes_Minimum_minimum_test_ordinary_conjugation

set_option autoImplicit false


section

/-! Arithmetic steps from the minimum-parameter proof, Section 5.2. -/
namespace FourCubes.Minimum































































/-- A Bézout identity over the integers remains a primitivity certificate
after embedding the coordinates in a larger coefficient ring. -/
private theorem integer_primitive_maps_to_pair_primitive {R : Type*} [CommRing R]
    (embed : ℤ →+* R) {x y z w u v s t : ℤ}
    (hbez : u*x+v*y+s*z+t*w = 1) :
    ∀ q : R, q ∣ embed x → q ∣ embed y → q ∣ embed z → q ∣ embed w → q ∣ 1 := by
  intro q hx hy hz hw
  have h := congrArg embed hbez
  simp only [map_add, map_mul, map_one] at h
  rw [← h]
  exact dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right hx _) (dvd_mul_of_dvd_right hy _))
    (dvd_mul_of_dvd_right hz _)) (dvd_mul_of_dvd_right hw _)
































end FourCubes.Minimum

end

section

namespace FourCubes.Minimum

set_option maxHeartbeats 2500000

open MvPolynomial







































section ShiftedCoordinates



































variable {F : Type*} [Field F] (g : p2m_FourCubes_MinimumTestFamily_E →+* F) (e y : Fin 6 → F)























end ShiftedCoordinates

section ExceptionalPencils











end ExceptionalPencils





section CoefficientField

variable {K : Type*} [Field K] (f : p2m_FourCubes_MinimumTestFamily_E →+* K)















































































end CoefficientField

section OrdinaryCoordinates



























































private theorem minimum_test_ordinary_coefficients :
    minimumTestHOrdinary.map (map (Int.castRingHom p2m_FourCubes_MinimumTestFamily_E)) = minimumTestH.map ordinarySub := by
  let q := minimumTestH.map ordinarySub
  have h : q.map coefficientConj = q := minimum_test_ordinary_conjugation
  apply Quadruple.ext
  · exact map_integralCoefficients q.x (congrArg Quadruple.x h)
  · exact map_integralCoefficients q.y (congrArg Quadruple.y h)
  · exact map_integralCoefficients q.z (congrArg Quadruple.z h)
  · exact map_integralCoefficients q.w (congrArg Quadruple.w h)





private theorem minimum_ordinary_eval_substitution (s : TestVariable → ℤ) (p : MvPolynomial TestVariable p2m_FourCubes_MinimumTestFamily_E) :
    eval (fun k => (s k : p2m_FourCubes_MinimumTestFamily_E)) (ordinarySub p) = eval (minimumOrdinaryTestInput s) p := by
  have h : (eval (fun k => (s k : p2m_FourCubes_MinimumTestFamily_E))).comp ordinarySub = eval (minimumOrdinaryTestInput s) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, minimumOrdinarySubstitution, eval₂Hom_C, eval_C]
    · intro i
      simp only [RingHom.comp_apply, eval_X, minimumOrdinaryTestInput]
  exact DFunLike.congr_fun h p

/-- Evaluation of the ordinary integral polynomials agrees with the
Eisenstein test family at the prescribed conjugate inputs. -/
private theorem minimum_test_ordinary_eval (s : TestVariable → ℤ) :
    (minimumTestHOrdinary.map (eval s)).map (Int.castRingHom p2m_FourCubes_MinimumTestFamily_E) =
      minimumTestH.map (eval (minimumOrdinaryTestInput s)) := by
  have he (p : MvPolynomial TestVariable ℤ) :
      (Int.castRingHom p2m_FourCubes_MinimumTestFamily_E) (eval s p) = eval (fun k => (s k : p2m_FourCubes_MinimumTestFamily_E)) (map (Int.castRingHom p2m_FourCubes_MinimumTestFamily_E) p) :=
    (eval₂_comp (Int.castRingHom p2m_FourCubes_MinimumTestFamily_E) s p).trans (eval_map (Int.castRingHom p2m_FourCubes_MinimumTestFamily_E) _ _).symm
  have hf := congrArg (Quadruple.map (eval (fun k => (s k : p2m_FourCubes_MinimumTestFamily_E)))) minimum_test_ordinary_coefficients
  simp only [Quadruple.map, minimum_ordinary_eval_substitution] at hf
  apply Quadruple.ext
  · simpa only [Quadruple.map, he] using congrArg Quadruple.x hf
  · simpa only [Quadruple.map, he] using congrArg Quadruple.y hf
  · simpa only [Quadruple.map, he] using congrArg Quadruple.z hf
  · simpa only [Quadruple.map, he] using congrArg Quadruple.w hf



























end OrdinaryCoordinates

end FourCubes.Minimum

end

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





private theorem minimum_test_rational_table_eval (s : TestVariable → ℤ) (r : Fin 11) (k : Bool) :
    (minimumTestRationalTable r k).eval (fun i => (s i : ℚ)) =
      rationalCoordinate k (minimumRationalEmbedding
        ((minimumTestCanonicalGcd (algebraMap p2m_FourCubes_MinimumGcdNormalization_E TestField) r).eval
          (algebraMap p2m_FourCubes_MinimumGcdNormalization_E TestField ∘ minimumOrdinaryTestInput s))) := by
  let f := algebraMap p2m_FourCubes_MinimumGcdNormalization_E TestField
  let g := minimumRationalEmbedding
  let α := minimumOrdinarySubstitution (f QuadraticAlgebra.omega)
  let x : TestVariable → TestField := fun i => (s i : TestField)
  let p := minimumTestCanonicalGcd f r
  have hx : (fun i => algebraMap ℚ MinimumRationalEisenstein (s i : ℚ)) = g ∘ x := by
    funext i
    simp only [x, Function.comp_apply, map_intCast]
  have hcomp : (eval x).comp α = eval (f ∘ minimumOrdinaryTestInput s) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [α, minimumOrdinarySubstitution]
    · intro i
      have h αi : eval x (map f αi) = f (eval (fun j => (s j : p2m_FourCubes_MinimumGcdNormalization_E)) αi) := by
        simpa only [x, Function.comp_def, map_intCast] using
          eval_mapped_point f (fun j => (s j : p2m_FourCubes_MinimumGcdNormalization_E)) αi
      have hi := DFunLike.congr_fun (minimumOrdinarySubstitution_map f) (X i)
      change map f (minimumOrdinarySubstitution (QuadraticAlgebra.omega : p2m_FourCubes_MinimumGcdNormalization_E) (X i)) =
        α (map f (X i)) at hi
      rw [map_X] at hi
      rw [RingHom.comp_apply, eval_X, ← hi, h]
      rfl
  unfold minimumTestRationalTable
  rw [coordinatePolynomial_eval, hx, eval_mapped_point]
  exact congrArg (fun z => rationalCoordinate k (g z)) (DFunLike.congr_fun hcomp p)

/-- On primitive ordinary test values in the retained open, an
arbitrary covering map recovers the rational table using one of its
finitely many polynomial maps from §5.1. -/
theorem _root_.solution {σ : Type*}
    (q : Quadruple (MvPolynomial σ p2m_FourCubes_MinimumGcdNormalization_E)) (hq : q.cubeSum = 0) :
    ∃ family : Finset (Fin 11 → Bool → MvPolynomial σ ℚ),
      ∀ (t : σ → ℤ) (s : TestVariable → ℤ),
        (let H := minimumTestHOrdinary.map (eval s);
          ∃ u v w z : ℤ, u*H.x + v*H.y + w*H.z + z*H.w = 1) →
        (∀ r : Fin 11, (minimumSelectPair QuadraticAlgebra.omega (minimumGcdRow r)
          (minimumTestH.map (eval (minimumOrdinaryTestInput s)))).1 ≠ 0) →
        (let H := (minimumTestHOrdinary.map (eval s)).map (Int.castRingHom p2m_FourCubes_MinimumGcdNormalization_E);
          q.map (eval fun i => (t i : p2m_FourCubes_MinimumGcdNormalization_E)) = H ∨ q.map (eval fun i => (t i : p2m_FourCubes_MinimumGcdNormalization_E)) = H.scale (-1)) →
        ∃ P ∈ family, ∀ r k,
          (P r k).eval (fun i => (t i : ℚ)) = (minimumTestRationalTable r k).eval (fun i => (s i : ℚ)) := by
  obtain ⟨family,hf⟩ := finite_minimum_cover_canonical_family_on_open q hq
  refine ⟨family, fun t s hbez ho hh => ?_⟩
  obtain ⟨u,v,w,z,hbez⟩ := hbez
  have hp : MinimumTestPrimitive (minimumTestH.map (eval (minimumOrdinaryTestInput s))) := by
    rw [← minimum_test_ordinary_eval s]
    exact integer_primitive_maps_to_pair_primitive (Int.castRingHom p2m_FourCubes_MinimumGcdNormalization_E) hbez
  obtain ⟨P,hP,hvalue⟩ := hf t (minimumOrdinaryTestInput s) hp ho (by
    simpa only [minimum_test_ordinary_eval s] using hh)
  refine ⟨P,hP,fun r k => ?_⟩
  rw [minimum_test_rational_table_eval]
  cases k
  · exact (hvalue r).1
  · exact (hvalue r).2

end FourCubes.Minimum

end
