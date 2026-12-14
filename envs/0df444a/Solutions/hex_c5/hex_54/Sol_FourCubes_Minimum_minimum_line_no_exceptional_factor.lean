-- Prove2me | solution 1 for FourCubes.Minimum.minimum_line_no_exceptional_factor
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T22:37:18.469756+00:00
-- url     : https://prove2.me/submissions/e9ee6bc7-87ba-4133-ac8a-73b2d413e823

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
import Theorems.hex_1f.hex_6d.Thm_FourCubes_Minimum_minimum_line_value_at_third_ne_zero

set_option autoImplicit false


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



private theorem field_eisenstein_injective (hf : Function.Injective f) :
    Function.Injective (eisensteinValue (f QuadraticAlgebra.omega)) := by
  intro a b h
  rw [← field_eisenstein f a, ← field_eisenstein f b] at h
  cases a
  cases b
  simpa only [QuadraticAlgebra.mk.injEq, Eisenstein.mk.injEq] using hf h

private theorem field_omega_relation : (f QuadraticAlgebra.omega)^2 + f QuadraticAlgebra.omega + 1 = 0 := by
  have h : (QuadraticAlgebra.omega : p2m_FourCubes_MinimumTestFamily_E)^2 + QuadraticAlgebra.omega + 1 = 0 := by decide
  simpa only [map_pow, map_add, map_one, map_zero] using congrArg f h



















/-- The cleared line polynomial has no exceptional coordinate as a factor.
At a non-endpoint the corresponding y coefficient gives a witness.
At an endpoint the linear form in Z gives a witness. -/
theorem _root_.solution (hf : Function.Injective f)
    (i j k : Fin 6) (hij : i ≠ j) :
    ¬ (X (.inl k) : MvPolynomial TestVariable K) ∣
      minimumLinePolynomial (f QuadraticAlgebra.omega) i j := by
  classical
  let ω := f QuadraticAlgebra.omega
  let slots := (Finset.univ.erase i).erase j
  have value_ne (l : Fin 6) (hil : i ≠ l) (hjl : j ≠ l) :
      (∑ n : Fin 3, minimumLineCoefficients ω i j n * basePointCoordinate ω l n) ≠ 0 :=
    minimum_line_value_at_third_ne_zero ω (field_omega_relation f) (field_eisenstein_injective f hf)
      i j l hij hil hjl
  have eval_zero (s : TestVariable → K) (hs : s (.inl k) = 0)
      (hd : X (.inl k) ∣ minimumLinePolynomial ω i j) :
      eval s (minimumLinePolynomial ω i j) = 0 := by
    have h := map_dvd (eval s) hd
    simpa only [eval_X, hs, zero_dvd_iff] using h
  by_cases hk : k ∈ slots
  · let s : TestVariable → K := Sum.elim (fun l => if l = k then 0 else 1)
      (Sum.elim (fun l => if l = k then 1 else 0) (fun _ => 0))
    have hv : eval s (minimumLinePolynomial ω i j) =
        ∑ n : Fin 3, minimumLineCoefficients ω i j n * basePointCoordinate ω k n := by
      simp only [minimumLinePolynomial, map_add, map_mul, map_prod, map_sum, eval_C, eval_X,
        s, Sum.elim_inl, Sum.elim_inr, mul_zero, Finset.sum_const_zero, zero_add]
      change (∑ l ∈ slots, (∏ m ∈ slots.erase l, (if m = k then 0 else 1 : K)) *
        ((∑ n, minimumLineCoefficients ω i j n * basePointCoordinate ω l n) *
          (if l = k then 1 else 0))) = _
      rw [Finset.sum_eq_single k]
      · have hp : (∏ m ∈ slots.erase k, (if m = k then 0 else 1 : K)) = 1 :=
          Finset.prod_eq_one fun m hm => if_neg (Finset.ne_of_mem_erase hm)
        simp [hp]
      · intro l _ hl
        simp [hl]
      · exact fun hn => (hn hk).elim
    have hki : k ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
    have hkj : k ≠ j := Finset.ne_of_mem_erase hk
    exact fun hd => value_ne k hki.symm hkj.symm (hv.symm.trans (eval_zero s (by simp [s]) hd))
  · have third : ∀ i j : Fin 6, ∃ l, i ≠ l ∧ j ≠ l := by decide
    obtain ⟨l,hil,hjl⟩ := third i j
    let s : TestVariable → K := Sum.elim (fun l => if l = k then 0 else 1)
      (Sum.elim (fun _ => 0) (basePointCoordinate ω l))
    have hp : (∏ m ∈ slots, (if m = k then 0 else 1 : K)) = 1 :=
      Finset.prod_eq_one fun m hm => if_neg (fun (h : m = k) => hk (h ▸ hm))
    have hv : eval s (minimumLinePolynomial ω i j) =
        ∑ n : Fin 3, minimumLineCoefficients ω i j n * basePointCoordinate ω l n := by
      simp only [minimumLinePolynomial, map_add, map_mul, map_prod, map_sum, eval_C, eval_X,
        s, Sum.elim_inl, Sum.elim_inr, mul_zero, Finset.sum_const_zero, add_zero]
      change (∏ m ∈ slots, (if m = k then 0 else 1 : K)) * _ = _
      rw [hp, one_mul]
    exact fun hd => value_ne l hil hjl (hv.symm.trans (eval_zero s (by simp [s]) hd))





















































end CoefficientField

section OrdinaryCoordinates































































































end OrdinaryCoordinates

end FourCubes.Minimum

end
