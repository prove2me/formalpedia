-- Prove2me | solution 1 for FourCubes.Minimum.polynomial_pair_gcd_specializes
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T22:41:09.265016+00:00
-- url     : https://prove2.me/submissions/87fcff9d-cf41-427d-8a9d-5fd146f55614

import Mathlib.Algebra.Divisibility.Units
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.UniqueFactorizationDomain.Defs
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Definitions.hex_bd.hex_85.Def_FourCubesMinimum_FourCubes_Forward
import Definitions.hex_95.hex_8a.Def_FourCubesMinimum_FourCubes_CommonFactor
import Definitions.hex_af.hex_8a.Def_FourCubesMinimum_FourCubes_Ordered
import Definitions.hex_04.hex_ee.Def_FourCubesMinimum_FourCubes_EisensteinNorm
import Definitions.hex_03.hex_4f.Def_FourCubesMinimum_FourCubes_MinimumArithmetic
import Theorems.hex_55.hex_dd.Thm_FourCubes_Eisenstein_integerRing_lambda_prime
import Theorems.hex_75.hex_9f.Thm_FourCubes_Eisenstein_isUnit_coefficients
import Theorems.hex_b7.hex_6b.Thm_FourCubes_Minimum_primitive_normalized_pair_correction

set_option autoImplicit false


section

/-!
# The Eisenstein norm and congruence direction

The kernel of evaluation at a root of X² + X + 1 modulo d has an element
of least positive norm. Euclidean division shows that this element
generates the kernel. The determinant of two particular multiples gives
the exact norm d without a separate finite-index computation.
-/

namespace FourCubes
namespace Eisenstein



















































private theorem integerRing_unit_coefficients {x : IntegerRing} (hx : IsUnit x) :
    (x.re, x.im) ∈ ([(1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (-1, -1)] :
      List (ℤ × ℤ)) := by
  let f : IntegerRing →* Eisenstein ℤ :=
    { toFun := integerRingCoeffs
      map_one' := rfl
      map_mul' := integerRingCoeffs_mul }
  exact isUnit_coefficients (hx.map f)





















end Eisenstein
end FourCubes

end

section

/-! Arithmetic steps from the minimum-parameter proof, Section 5.2. -/
namespace FourCubes.Minimum












/-- The three linear factors used in the pair-gcd argument. -/
private theorem cube_pair_factors {R : Type*} [CommRing R]
    (ω x y : R) (hω : ω^2 + ω + 1 = 0) :
    (x+y)*(x+ω*y)*(x+ω^2*y) = x^3+y^3 := by
  have hc : ω^3 = 1 := by
    linear_combination (ω-1)*hω
  have hq : ω^2 = -ω-1 := by linear_combination hω
  calc
    (x+y)*(x+ω*y)*(x+ω^2*y) =
        (x+y)*(x^2 + (ω + ω^2)*x*y + ω^3*y^2) := by ring
    _ = x^3+y^3 := by rw [hc, hq]; ring

/-- Section 5.1 cancellation after removing a common polynomial factor.
The reduced factors are relatively prime in the polynomial ring. -/
private theorem reduced_pair_complement_divisibility {R : Type*}
    [CommRing R] [IsDomain R] [DecompositionMonoid R]
    {g a c aRest cRest : R} (hg : g ≠ 0) (hcoprime : IsRelPrime a c)
    (hidentity : (g*a)*aRest + (g*c)*cRest = 0) :
    c ∣ aRest ∧ a ∣ cRest := by
  have he : a*aRest = -(c*cRest) := by
    apply mul_left_cancel₀ hg
    linear_combination hidentity
  have hneg : c*cRest = -(a*aRest) := by
    linear_combination he
  have hc : c ∣ a*aRest := ⟨-cRest, by rw [he, mul_neg]⟩
  have ha : a ∣ c*cRest := ⟨-aRest, by rw [hneg, mul_neg]⟩
  exact ⟨hcoprime.symm.dvd_of_dvd_mul_left hc, hcoprime.dvd_of_dvd_mul_left ha⟩








































private theorem pairRoot_next {R : Type*} [CommRing R] (ω : R) (hc : ω^3 = 1)
    (i : Fin 3) : pairRoot ω (i+1) = ω * pairRoot ω i := by
  fin_cases i
  · change ω^1 = ω * ω^0
    simp
  · change ω^2 = ω * ω^1
    ring
  · change ω^0 = ω * ω^2
    rw [pow_zero, ← pow_succ' _ 2, hc]

private theorem pairRoot_second {R : Type*} [CommRing R] (ω : R) (hc : ω^3 = 1)
    (i : Fin 3) : pairRoot ω ((i+1)+1) = ω^2 * pairRoot ω i := by
  rw [pairRoot_next ω hc (i+1), pairRoot_next ω hc i, pow_two, mul_assoc]

private theorem dvd_of_dvd_cube_unit_mul {R : Type*} [CommRing R] {u q r : R}
    (hu : u^3 = 1) (h : q ∣ u*r) : q ∣ r := by
  have he : u^2*(u*r) = r := by rw [← mul_assoc, ← pow_succ, hu, one_mul]
  exact he ▸ dvd_mul_of_dvd_right h _

/-- Arbitrary selections of the first factor in each of the two pairs
have the same correction bound, since cycling the roots is a unit
change in the paired coordinate. -/
private theorem primitive_pair_correction_cyclic {R : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {ω g a c d x y z w : R}
    (hω : ω^2 + ω + 1 = 0) (hlam : Prime (1-ω))
    (i j : Fin 3) (hda : d ∣ a) (hdc : d ∣ c)
    (hleft : x+pairRoot ω i*y = g*a) (hright : z+pairRoot ω j*w = g*c)
    (hleftRest : c ∣ (x+pairRoot ω (i+1)*y)*(x+pairRoot ω ((i+1)+1)*y))
    (hrightRest : a ∣ (z+pairRoot ω (j+1)*w)*(z+pairRoot ω ((j+1)+1)*w))
    (hprim : ∀ q : R, q ∣ x → q ∣ y → q ∣ z → q ∣ w → q ∣ 1) :
    ∃ k : Fin 3, ∃ u : Rˣ, d = (1-ω)^k.val * (u : R) := by
  have hc : ω^3 = 1 := by linear_combination (ω-1)*hω
  have hunit (l : Fin 3) : (pairRoot ω l)^3 = 1 := by
    unfold pairRoot
    rw [← pow_mul, Nat.mul_comm, pow_mul, hc, one_pow]
  apply primitive_normalized_pair_correction hω hlam hda hdc hleft hright
  · simpa only [pairRoot_next ω hc, pairRoot_second ω hc, pow_two, mul_assoc] using hleftRest
  · simpa only [pairRoot_next ω hc, pairRoot_second ω hc, pow_two, mul_assoc] using hrightRest
  · intro q hx hy hz hw
    exact hprim q hx (dvd_of_dvd_cube_unit_mul (hunit i) hy)
      hz (dvd_of_dvd_cube_unit_mul (hunit j) hw)




/-- Section 5.1 over the concrete Eisenstein integer ring. The exponent
bound uses the verified Euclidean ring and the prime of norm three. -/
private theorem integral_eisenstein_pair_correction
    {g a c d x y z w : Eisenstein.IntegerRing}
    (i j : Fin 3) (hda : d ∣ a) (hdc : d ∣ c)
    (hleft : x+pairRoot QuadraticAlgebra.omega i*y = g*a)
    (hright : z+pairRoot QuadraticAlgebra.omega j*w = g*c)
    (hleftRest : c ∣ (x+pairRoot QuadraticAlgebra.omega (i+1)*y)*
      (x+pairRoot QuadraticAlgebra.omega ((i+1)+1)*y))
    (hrightRest : a ∣ (z+pairRoot QuadraticAlgebra.omega (j+1)*w)*
      (z+pairRoot QuadraticAlgebra.omega ((j+1)+1)*w))
    (hprim : ∀ q : Eisenstein.IntegerRing, q ∣ x → q ∣ y → q ∣ z → q ∣ w → q ∣ 1) :
    ∃ k : Fin 3, ∃ u : Eisenstein.IntegerRingˣ,
      d = (1-QuadraticAlgebra.omega)^k.val * (u : Eisenstein.IntegerRing) := by
  have hω : (QuadraticAlgebra.omega : Eisenstein.IntegerRing)^2 +
      QuadraticAlgebra.omega + 1 = 0 := by decide
  exact primitive_pair_correction_cyclic hω Eisenstein.integerRing_lambda_prime i j hda hdc
    hleft hright hleftRest hrightRest hprim




private theorem integral_eisenstein_correction_mem {d : Eisenstein.IntegerRing}
    (h : ∃ k : Fin 3, ∃ u : Eisenstein.IntegerRingˣ,
      d = (1-QuadraticAlgebra.omega)^k.val * (u : Eisenstein.IntegerRing)) :
    d ∈ integralEisensteinCorrections := by
  classical
  obtain ⟨k, u, rfl⟩ := h
  unfold integralEisensteinCorrections
  refine Finset.mem_image.mpr ⟨(k, ((u : Eisenstein.IntegerRing).re, (u : Eisenstein.IntegerRing).im)), ?_, ?_⟩
  · exact Finset.mem_product.mpr ⟨Finset.mem_univ _, List.mem_toFinset.mpr
      (Eisenstein.integerRing_unit_coefficients u.isUnit)⟩
  · rfl




/-- Multiplying both arguments by the same scalar multiplies their gcd
up to one unit, including when one of the arguments is zero. -/
private theorem integralPairGcd_mul_associated (g a c : Eisenstein.IntegerRing) :
    Associated (g * integralPairGcd a c) (integralPairGcd (g*a) (g*c)) := by
  classical
  letI : GCDMonoid Eisenstein.IntegerRing := EuclideanDomain.gcdMonoid _
  exact (gcd_mul_left' g a c).symm

/-- For a primitive hit, the numerical gcd differs from the evaluated
polynomial common factor by an element of the concrete finite list. -/
private theorem integral_pair_gcd_specialization
    {g a c x y z w : Eisenstein.IntegerRing}
    (i j : Fin 3)
    (hleft : x+pairRoot QuadraticAlgebra.omega i*y = g*a)
    (hright : z+pairRoot QuadraticAlgebra.omega j*w = g*c)
    (hleftRest : c ∣ (x+pairRoot QuadraticAlgebra.omega (i+1)*y)*
      (x+pairRoot QuadraticAlgebra.omega ((i+1)+1)*y))
    (hrightRest : a ∣ (z+pairRoot QuadraticAlgebra.omega (j+1)*w)*
      (z+pairRoot QuadraticAlgebra.omega ((j+1)+1)*w))
    (hprim : ∀ q : Eisenstein.IntegerRing, q ∣ x → q ∣ y → q ∣ z → q ∣ w → q ∣ 1) :
    ∃ correction ∈ integralEisensteinCorrections,
      integralPairGcd (x+pairRoot QuadraticAlgebra.omega i*y)
        (z+pairRoot QuadraticAlgebra.omega j*w) = correction * g := by
  obtain ⟨k, u, hu⟩ := integral_eisenstein_pair_correction i j
    (EuclideanDomain.gcd_dvd_left a c) (EuclideanDomain.gcd_dvd_right a c)
    hleft hright hleftRest hrightRest hprim
  obtain ⟨v, hv⟩ := integralPairGcd_mul_associated g a c
  refine ⟨(1-QuadraticAlgebra.omega)^k.val * (↑(u*v) : Eisenstein.IntegerRing),
    integral_eisenstein_correction_mem ⟨k, u*v, rfl⟩, ?_⟩
  rw [hleft, hright, ← hv, integralPairGcd, hu, Units.val_mul]
  ring




/-- Rotate the selected root to the first position without changing the
sum-of-cubes factorization. -/
private theorem cube_pair_factors_cyclic {R : Type*} [CommRing R] (ω x y : R)
    (hω : ω^2 + ω + 1 = 0) (i : Fin 3) :
    (x+pairRoot ω i*y)*(x+pairRoot ω (i+1)*y)*(x+pairRoot ω ((i+1)+1)*y) = x^3+y^3 := by
  have hc : ω^3 = 1 := by linear_combination (ω-1)*hω
  have hi : (pairRoot ω i)^3 = 1 := by
    unfold pairRoot
    rw [← pow_mul, Nat.mul_comm, pow_mul, hc, one_pow]
  have h := cube_pair_factors ω x (pairRoot ω i*y) hω
  rw [mul_pow, hi, one_mul] at h
  simpa only [pairRoot_next ω hc, pairRoot_second ω hc, pow_two, mul_assoc] using h



/-- Apply the finite specialization correction to a single polynomial
row of a four-cube solution map. Only a pair of identically zero selected
polynomials is excluded. -/
theorem _root_.solution {σ : Type*}
    (X Y Z W : MvPolynomial σ Eisenstein.IntegerRing)
    (hidentity : X^3+Y^3+Z^3+W^3 = 0) (i j : Fin 3)
    (point : σ → Eisenstein.IntegerRing)
    (hprim : ∀ q : Eisenstein.IntegerRing,
      q ∣ X.eval point → q ∣ Y.eval point → q ∣ Z.eval point → q ∣ W.eval point → q ∣ 1)
    (hpair : X + MvPolynomial.C (pairRoot QuadraticAlgebra.omega i)*Y ≠ 0 ∨
      Z + MvPolynomial.C (pairRoot QuadraticAlgebra.omega j)*W ≠ 0) :
    ∃ correction ∈ integralEisensteinCorrections,
      integralPairGcd (X.eval point+pairRoot QuadraticAlgebra.omega i*Y.eval point)
        (Z.eval point+pairRoot QuadraticAlgebra.omega j*W.eval point) =
      correction * (polynomialPairGcd (X+MvPolynomial.C (pairRoot QuadraticAlgebra.omega i)*Y)
        (Z+MvPolynomial.C (pairRoot QuadraticAlgebra.omega j)*W)).eval point := by
  letI : GCDMonoid (MvPolynomial σ Eisenstein.IntegerRing) :=
    UniqueFactorizationMonoid.toGCDMonoid _
  let ω : Eisenstein.IntegerRing := QuadraticAlgebra.omega
  let coeff (k : Fin 3) : MvPolynomial σ Eisenstein.IntegerRing := MvPolynomial.C (pairRoot ω k)
  let A := X + coeff i * Y
  let B := Z + coeff j * W
  let g := polynomialPairGcd A B
  let aRest := (X+coeff (i+1)*Y)*(X+coeff ((i+1)+1)*Y)
  let cRest := (Z+coeff (j+1)*W)*(Z+coeff ((j+1)+1)*W)
  have hω : ω^2 + ω + 1 = 0 := by decide
  have hpω : (MvPolynomial.C ω : MvPolynomial σ Eisenstein.IntegerRing)^2 + MvPolynomial.C ω + 1 = 0 := by
    simpa only [map_pow, map_add, map_one, map_zero] using
      congrArg (MvPolynomial.C : Eisenstein.IntegerRing →+* MvPolynomial σ Eisenstein.IntegerRing) hω
  have hcoeff (k : Fin 3) : coeff k = pairRoot (MvPolynomial.C ω) k := by simp [coeff, pairRoot]
  have heA : A*aRest = X^3+Y^3 := by
    unfold A aRest
    simp only [hcoeff]
    rw [← mul_assoc]
    exact cube_pair_factors_cyclic _ _ _ hpω _
  have heB : B*cRest = Z^3+W^3 := by
    unfold B cRest
    simp only [hcoeff]
    rw [← mul_assoc]
    exact cube_pair_factors_cyclic _ _ _ hpω _
  have hgne : g ≠ 0 := by
    intro h
    have hag : gcd A B = 0 := h
    exact hpair.elim (fun ha => ha ((gcd_eq_zero_iff A B).mp hag).1)
      (fun hb => hb ((gcd_eq_zero_iff A B).mp hag).2)
  obtain ⟨a, c, ha, hc, hcop⟩ := extract_gcd A B
  change A = g*a at ha
  change B = g*c at hc
  have hh : (g*a)*aRest+(g*c)*cRest = 0 := by
    rw [← ha, ← hc, heA, heB, ← add_assoc]
    exact hidentity
  obtain ⟨haRest, hcRest⟩ :=
    reduced_pair_complement_divisibility hgne (gcd_isUnit_iff_isRelPrime.mp hcop) hh
  have hea := congrArg (MvPolynomial.eval point) ha
  have hec := congrArg (MvPolynomial.eval point) hc
  simp only [A, B, coeff, map_add, map_mul, MvPolynomial.eval_C] at hea hec
  have hda := map_dvd (MvPolynomial.eval point) haRest
  have hdc := map_dvd (MvPolynomial.eval point) hcRest
  simp only [aRest, cRest, coeff, map_add, map_mul, MvPolynomial.eval_C] at hda hdc
  exact integral_pair_gcd_specialization i j hea hec hda hdc hprim








end FourCubes.Minimum

end
