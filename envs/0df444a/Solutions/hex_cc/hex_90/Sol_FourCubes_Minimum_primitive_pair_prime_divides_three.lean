-- Prove2me | solution 1 for FourCubes.Minimum.primitive_pair_prime_divides_three
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T22:38:02.737038+00:00
-- url     : https://prove2.me/submissions/e6780094-ee82-4741-b222-6263d632085a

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
import Theorems.hex_05.hex_8f.Thm_FourCubes_Minimum_eisenstein_roots_distinct
import Theorems.hex_14.hex_dc.Thm_FourCubes_Minimum_reduced_pair_residue_obstruction

set_option autoImplicit false


section

/-! Arithmetic steps from the minimum-parameter proof, Section 5.2. -/
namespace FourCubes.Minimum














































/-- At a primitive hit, a prime common divisor of the two reduced pair
values must divide three. -/
theorem _root_.solution {R : Type*} [CommRing R] [IsDomain R]
    {ω q g a c x y z w : R} (hω : ω^2 + ω + 1 = 0) (hq : Prime q)
    (ha : q ∣ a) (hc : q ∣ c)
    (hleft : x+y = g*a) (hright : z+w = g*c)
    (hleftRest : c ∣ (x+ω*y)*(x+ω^2*y))
    (hrightRest : a ∣ (z+ω*w)*(z+ω^2*w))
    (hprim : ∀ q : R, q ∣ x → q ∣ y → q ∣ z → q ∣ w → q ∣ 1) :
    q ∣ (3 : R) := by
  by_contra hthree
  let I : Ideal R := Ideal.span {q}
  letI : I.IsPrime := (Ideal.span_singleton_prime hq.ne_zero).mpr hq
  let reduce := Ideal.Quotient.mk I
  have test (r : R) : reduce r = 0 ↔ q ∣ r :=
    Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
  have hω' : reduce ω ^ 2 + reduce ω + 1 = 0 := by
    simpa only [map_add, map_pow, map_one, map_zero] using congrArg reduce hω
  have hd3 : (3 : R ⧸ I) ≠ 0 := by
    intro h
    exact hthree ((test 3).mp (by
      change Ideal.Quotient.mk I (3 : R) = 0
      simpa only [map_ofNat] using h))
  obtain ⟨h₁, h₂, _⟩ := eisenstein_roots_distinct hω' hd3
  have hw₁ : reduce 1 ≠ reduce ω := by simpa only [map_one] using h₁
  have hw₂ : reduce 1 ≠ reduce (ω^2) := by simpa only [map_one, map_pow] using h₂
  have left : x + 1*y = g*a := by simpa only [one_mul] using hleft
  have right : z + 1*w = g*c := by simpa only [one_mul] using hright
  obtain ⟨hx, hy, hz, hw⟩ := reduced_pair_residue_obstruction reduce
    ((test q).mpr (dvd_refl q)) ha hc left right hleftRest hrightRest hw₁ hw₂ hw₁ hw₂
  exact hq.not_dvd_one (hprim q ((test x).mp hx) ((test y).mp hy)
    ((test z).mp hz) ((test w).mp hw))

















































end FourCubes.Minimum

end
