-- Prove2me | solution 1 for FourCubes.Minimum.minimum_ordinary_inert_base_sums
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T22:58:04.355575+00:00
-- url     : https://prove2.me/submissions/745d7694-ff42-4da1-8ca9-894454854668

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Divisibility.Units
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Int.NatAbs
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Order.PiLex
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.IntegralNormalization
import Mathlib.RingTheory.Polynomial.ScaleRoots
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
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Definitions.hex_bd.hex_85.Def_FourCubesMinimum_FourCubes_Forward
import Definitions.hex_21.hex_1a.Def_FourCubesMinimum_FourCubes_IntegerBoxSieve
import Definitions.hex_af.hex_ec.Def_FourCubesMinimum_FourCubes_MinimumBranchDegree
import Definitions.hex_15.hex_23.Def_FourCubesMinimum_FourCubes_MinimumQuadraticDescent
import Definitions.hex_01.hex_12.Def_FourCubesMinimum_FourCubes_PolynomialShear
import Definitions.hex_95.hex_8a.Def_FourCubesMinimum_FourCubes_CommonFactor
import Definitions.hex_80.hex_d5.Def_FourCubesMinimum_FourCubes_CoprimeEliminationCertificate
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
import Definitions.hex_76.hex_1e.Def_FourCubesMinimum_FourCubes_MinimumTestFunctionField
import Definitions.hex_67.hex_07.Def_FourCubesMinimum_FourCubes_MinimumGcdNormalization
import Definitions.hex_dd.hex_a4.Def_FourCubesMinimum_FourCubes_MinimumPolynomialNorm
import Definitions.hex_de.hex_13.Def_FourCubesMinimum_FourCubes_MinimumRationalFunctionField
import Definitions.hex_30.hex_c7.Def_FourCubesMinimum_FourCubes_MinimumContent
import Definitions.hex_2e.hex_17.Def_FourCubesMinimum_FourCubes_MinimumPoleResidue
import Definitions.hex_c3.hex_1b.Def_FourCubesMinimum_FourCubes_MinimumRationalTableField
import Definitions.hex_a5.hex_c3.Def_FourCubesMinimum_FourCubes_MinimumTableVariety
import Definitions.hex_eb.hex_3c.Def_FourCubesMinimum_FourCubes_MinimumBranchComponents
import Definitions.hex_ee.hex_42.Def_FourCubesMinimum_FourCubes_MinimumTestProgression
import Definitions.hex_c0.hex_e7.Def_FourCubesMinimum_FourCubes_MinimumBranchDenominator
import Definitions.hex_da.hex_a6.Def_FourCubesMinimum_FourCubes_MinimumDensity
import Definitions.hex_04.hex_04.Def_FourCubesMinimum_FourCubes_MinimumCoprimeSieve
import Definitions.hex_d6.hex_28.Def_FourCubesMinimum_FourCubes_MinimumHilbertNormalization
import Definitions.hex_b1.hex_40.Def_FourCubesMinimum_FourCubes_MinimumCoprimeCertificate
import Definitions.hex_86.hex_48.Def_FourCubesMinimum_FourCubes_MinimumRootAvoidance
import Definitions.hex_f8.hex_5d.Def_FourCubesMinimum_FourCubes_MinimumPrimitiveCover
import Definitions.hex_e4.hex_7b.Def_FourCubesMinimum_FourCubes_MinimumIntegerCover
import Theorems.hex_de.hex_df.Thm_FourCubes_Minimum_minimumTestH_base_value
import Theorems.hex_34.hex_7a.Thm_FourCubes_Minimum_minimum_test_ordinary_conjugation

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



private theorem minimum_ordinary_base_input :
    minimumOrdinaryTestInput minimumOrdinaryBaseInput = minimumTestBaseInput := by
  funext i
  rcases i with i | (i | k)
  · fin_cases i <;> simp [minimumOrdinaryTestInput, minimumOrdinarySubstitution, ordinaryPair,
      minimumOrdinaryBaseInput, minimumTestBaseInput, ordinaryRealSlot, ordinaryImaginarySlot]
  · fin_cases i <;> simp [minimumOrdinaryTestInput, minimumOrdinarySubstitution, ordinaryPair,
      minimumOrdinaryBaseInput, minimumTestBaseInput, ordinaryRealSlot, ordinaryImaginarySlot]
  · fin_cases k <;> simp [minimumOrdinaryTestInput, minimumOrdinarySubstitution,
      minimumOrdinaryBaseInput, minimumTestBaseInput]

private theorem minimum_test_ordinary_base_value :
    minimumTestHOrdinary.map (eval minimumOrdinaryBaseInput) = ⟨3,-6,5,4⟩ := by
  have h := minimum_test_ordinary_eval minimumOrdinaryBaseInput
  rw [minimum_ordinary_base_input, minimumTestH_base_value] at h
  apply Quadruple.ext
  · exact Int.cast_injective (by simpa only [Quadruple.map, Int.coe_castRingHom, Int.cast_ofNat] using congrArg Quadruple.x h)
  · exact Int.cast_injective (by simpa only [Quadruple.map, Int.coe_castRingHom, Int.cast_neg, Int.cast_ofNat] using congrArg Quadruple.y h)
  · exact Int.cast_injective (by simpa only [Quadruple.map, Int.coe_castRingHom, Int.cast_ofNat] using congrArg Quadruple.z h)
  · exact Int.cast_injective (by simpa only [Quadruple.map, Int.coe_castRingHom, Int.cast_ofNat] using congrArg Quadruple.w h)





















end OrdinaryCoordinates

end FourCubes.Minimum

end

section


namespace FourCubes.Minimum

open MvPolynomial





















private theorem minimumLeftPairSum_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (v : Quadruple R) (j : Fin 3) :
    minimumLeftPairSum (v.map f) j = f (minimumLeftPairSum v j) := by
  fin_cases j <;> simp [minimumLeftPairSum,Quadruple.map]

private theorem minimumRightPairSum_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (v : Quadruple R) (j : Fin 3) :
    minimumRightPairSum (v.map f) j = f (minimumRightPairSum v j) := by
  fin_cases j <;> simp [minimumRightPairSum,Quadruple.map]

private theorem minimumTotalSum_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (v : Quadruple R) : minimumTotalSum (v.map f) = f (minimumTotalSum v) := by
  simp [minimumTotalSum,Quadruple.map]













end FourCubes.Minimum

end

section


namespace FourCubes.Minimum

open MvPolynomial

private theorem eval_modEq_of_point_modEq {σ : Type*} (P : MvPolynomial σ ℤ)
    (n : ℕ) {a b : σ → ℤ} (h : ∀ i, a i ≡ b i [ZMOD (n : ℤ)]) :
    P.eval a ≡ P.eval b [ZMOD (n : ℤ)] := by
  rw [← ZMod.intCast_eq_intCast_iff]
  let f := Int.castRingHom (ZMod n)
  have he (u : σ → ℤ) : ((P.eval u : ℤ) : ZMod n) =
      P.eval₂ f (fun i => (u i : ZMod n)) := by
    exact MvPolynomial.eval₂_comp (Int.castRingHom (ZMod n)) u P
  have hp : (fun i => (a i : ZMod n)) = fun i => (b i : ZMod n) :=
    funext (fun i => (ZMod.intCast_eq_intCast_iff _ _ _).mpr (h i))
  rw [he, he, hp]









end FourCubes.Minimum

end

section


namespace FourCubes.Minimum

open MvPolynomial

/-- The retained ordinary base class makes the seven selected sums prime
to any prime above the size bound in §5.2. -/
theorem _root_.solution (p : ℕ) (hp : 19 < p) (s : TestVariable → ℤ)
    (hs : ∀ i, s i ≡ minimumOrdinaryBaseInput i [ZMOD (p : ℤ)]) :
    let q := minimumTestHOrdinary.map (eval s)
    (∀ j, ¬ (p : ℤ) ∣ minimumLeftPairSum q j) ∧
    (∀ j, minimumRightPairSum q j ≠ 0) ∧
    ¬ (p : ℤ) ∣ minimumTotalSum q := by
  let h := minimumTestHOrdinary
  let q := h.map (eval s)
  let q₀ : Quadruple ℤ := ⟨3,-6,5,4⟩
  have hdiv (P : MvPolynomial TestVariable ℤ) (hP : (P.eval minimumOrdinaryBaseInput).natAbs ≤ 19)
      (hP₀ : P.eval minimumOrdinaryBaseInput ≠ 0) : ¬ (p : ℤ) ∣ P.eval s := by
    intro hd
    have hbase := (eval_modEq_of_point_modEq P p hs).dvd_iff.mp hd
    exact (hP.trans_lt hp).not_ge (by simpa using Int.natAbs_le_of_dvd_ne_zero hbase hP₀)
  have hbase : h.map (eval minimumOrdinaryBaseInput) = q₀ := minimum_test_ordinary_base_value
  change (∀ j, ¬ (p : ℤ) ∣ minimumLeftPairSum q j) ∧
    (∀ j, minimumRightPairSum q j ≠ 0) ∧ ¬ (p : ℤ) ∣ minimumTotalSum q
  refine ⟨fun j => ?_,fun j => ?_,?_⟩
  · have h₀ := minimumLeftPairSum_map (eval minimumOrdinaryBaseInput) h j
    rw [hbase] at h₀
    rw [show q = _ from rfl,minimumLeftPairSum_map]
    exact hdiv _ (by rw [← h₀]; fin_cases j <;> decide) (by rw [← h₀]; fin_cases j <;> decide)
  · have h₀ := minimumRightPairSum_map (eval minimumOrdinaryBaseInput) h j
    rw [hbase] at h₀
    rw [show q = _ from rfl,minimumRightPairSum_map]
    have hv := hdiv (minimumRightPairSum h j)
      (by rw [← h₀]; fin_cases j <;> decide) (by rw [← h₀]; fin_cases j <;> decide)
    exact fun hz => hv (hz ▸ dvd_zero _)
  · have h₀ := minimumTotalSum_map (eval minimumOrdinaryBaseInput) h
    rw [hbase] at h₀
    rw [show q = _ from rfl,minimumTotalSum_map]
    exact hdiv _ (by rw [← h₀]; decide) (by rw [← h₀]; decide)







end FourCubes.Minimum

end
