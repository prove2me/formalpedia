-- Prove2me | solution 1 for FourCubes.Minimum.minimum_degree_one_branch_pole
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T23:09:57.700316+00:00
-- url     : https://prove2.me/submissions/c176fb0e-c41f-4c65-ade0-dc05fba9211d

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Divisibility.Units
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Algebra.Field.ZMod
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
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.ZMod.Basic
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
import Definitions.hex_35.hex_bf.Def_FourCubesMinimum_FourCubes_MinimumTestFamily
import Definitions.hex_c3.hex_ca.Def_FourCubesMinimum_FourCubes_MinimumCoverGcd
import Definitions.hex_76.hex_1e.Def_FourCubesMinimum_FourCubes_MinimumTestFunctionField
import Definitions.hex_67.hex_07.Def_FourCubesMinimum_FourCubes_MinimumGcdNormalization
import Definitions.hex_de.hex_13.Def_FourCubesMinimum_FourCubes_MinimumRationalFunctionField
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
import Theorems.hex_df.hex_f9.Thm_FourCubes_Minimum_integral_cross_multiply_of_equal_inverse
import Theorems.hex_f2.hex_e0.Thm_FourCubes_Minimum_mem_minimum_table_ideal_iff
import Theorems.hex_e9.hex_ef.Thm_FourCubes_Minimum_minimum_degree_one_branch_inverse
import Theorems.hex_3c.hex_68.Thm_FourCubes_Minimum_minimum_dominant_branch_polynomial_inverse_bound

set_option autoImplicit false


section

namespace FourCubes.Minimum

open MvPolynomial













private theorem minimum_table_polynomial_eval (P : MinimumTableAmbientRing) (s : TestVariable → ℚ) :
    (minimumTablePolynomialMap P).eval s =
      P.eval (fun i : Fin 11 × Bool => (minimumTestRationalTable i.1 i.2).eval s) := by
  have h : (eval s).comp minimumTablePolynomialMap.toRingHom =
      eval (fun i : Fin 11 × Bool => (minimumTestRationalTable i.1 i.2).eval s) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [minimumTablePolynomialMap]
    · intro i
      simp [minimumTablePolynomialMap]
  exact DFunLike.congr_fun h P









private theorem minimum_table_coordinate_function_field_mk (P : MinimumTableAmbientRing) :
    ((minimumTableCoordinateFunctionField (algebraMap MinimumTableCoordinateRing _
      (Ideal.Quotient.mk minimumTableIdeal P))) : MinimumOrdinaryFunctionField) =
      algebraMap MinimumOrdinaryPolynomial MinimumOrdinaryFunctionField (minimumTablePolynomialMap P) :=
  minimumTableCoordinateFunctionFieldData.property P

end FourCubes.Minimum

end

section

namespace FourCubes.Minimum

open MvPolynomial





private theorem eval_table_map {σ : Type*} (a : Fin 11 × Bool → MvPolynomial σ ℚ)
    (t : σ → ℚ) (P : MinimumTableAmbientRing) :
    (aeval a P).eval t = P.eval (fun i => (a i).eval t) := by
  have h : (eval t).comp (aeval a).toRingHom = eval (fun i => (a i).eval t) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp
    · intro i
      simp
  exact DFunLike.congr_fun h P













private theorem minimum_dominant_branch_embedding_mk {σ : Type*}
    (a : Fin 11 × Bool → MvPolynomial σ ℚ) (P : Ideal (MvPolynomial σ ℚ)) [P.IsPrime]
    (hdom : Ideal.comap (aeval a).toRingHom P = minimumTableIdeal) (Q : MinimumTableAmbientRing) :
    minimumDominantBranchEmbedding a P hdom
      (minimumTableCoordinateFunctionField (algebraMap MinimumTableCoordinateRing _
        (Ideal.Quotient.mk minimumTableIdeal Q))) =
      algebraMap (MinimumBranchCoordinateRing P) (FractionRing (MinimumBranchCoordinateRing P))
        (Ideal.Quotient.mk P (aeval a Q)) := by
  unfold minimumDominantBranchEmbedding
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply]
  erw [IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
  rfl



/-- Every point of a degree-one component satisfies the inverse
cross-multiplication equations. -/
private theorem minimum_branch_inverse_cross_at_point {σ : Type*}
    (a : Fin 11 × Bool → MvPolynomial σ ℚ) (P : Ideal (MvPolynomial σ ℚ))
    (t : σ → ℚ) (ht : P ≤ RingHom.ker (eval t))
    (A D : MinimumTableAmbientRing) (i : σ)
    (h : aeval a A - aeval a D*X i ∈ P) :
    A.eval (fun j => (a j).eval t) = D.eval (fun j => (a j).eval t)*t i := by
  have h' := ht h
  change (aeval a A - aeval a D*X i).eval t = 0 at h'
  rw [map_sub,map_mul,eval_X,eval_table_map,eval_table_map,sub_eq_zero] at h'
  exact h'





end FourCubes.Minimum

end

section

namespace FourCubes.Minimum

open MvPolynomial

/-- A degree-one component with at most ten parameters has a pole in at
least one pulled-back inverse coordinate. Away from its exceptional
denominator, each integral hit satisfies the pole coordinate equation. -/
theorem _root_.solution {n : ℕ}
    (a : Fin 11 × Bool → MvPolynomial (Fin n) ℚ) (P : Ideal (MvPolynomial (Fin n) ℚ)) [P.IsPrime]
    (hdom : Ideal.comap (aeval a).toRingHom P = minimumTableIdeal) (hn : n ≤ 10)
    (hdegree : letI := (minimumDominantBranchEmbedding a P hdom).toRingHom.toAlgebra
      Module.finrank minimumRationalTableField (FractionRing (MinimumBranchCoordinateRing P)) = 1) :
    ∃ f : MinimumOrdinaryFunctionField,
      f ∉ Set.range (algebraMap MinimumOrdinaryPolynomial MinimumOrdinaryFunctionField) ∧
      ∃ D : MinimumOrdinaryPolynomial, D ≠ 0 ∧
        ∀ (A B : MvPolynomial TestVariable ℤ), B ≠ 0 →
          algebraMap MinimumOrdinaryPolynomial MinimumOrdinaryFunctionField
              (map (algebraMap ℤ ℚ) A) /
            algebraMap MinimumOrdinaryPolynomial MinimumOrdinaryFunctionField
              (map (algebraMap ℤ ℚ) B) = f →
          ∀ s, D.eval (fun j => (s j : ℚ)) ≠ 0 → minimumComponentHit a P s →
            ∃ u : ℤ, A.eval s = B.eval s * u := by
  obtain ⟨C,D,hCD⟩ := minimum_degree_one_branch_inverse a P hdom hdegree
  let T := MinimumTableCoordinateRing
  let R := MinimumBranchCoordinateRing P
  let q := Ideal.Quotient.mk P
  let t := Ideal.Quotient.mk minimumTableIdeal
  let c := algebraMap T (FractionRing T)
  let j := algebraMap R (FractionRing R)
  let e := minimumTableCoordinateFunctionField
  let emb := minimumDominantBranchEmbedding a P hdom
  let w (i : Fin n) := e (c (t (C i)) / c (t (D i)))
  have hw (i : Fin n) : emb (w i) = j (q (X i)) := by
    have hne : emb (e (c (t (D i)))) ≠ 0 :=
      (map_ne_zero_iff (emb.toRingHom.comp (e.toRingHom.comp c))
        (emb.injective.comp (e.injective.comp (IsFractionRing.injective T _)))).mpr
          (fun h => (hCD i).1 (Ideal.Quotient.eq_zero_iff_mem.mp h))
    have h := Ideal.Quotient.eq_zero_iff_mem.mpr (hCD i).2
    change q (aeval a (C i) - aeval a (D i)*X i) = 0 at h
    have hm := congrArg j h
    rw [map_zero,map_sub,map_sub,map_mul,map_mul,sub_eq_zero] at hm
    dsimp only [w]
    rw [map_div₀,map_div₀]
    apply (div_eq_iff hne).mpr
    rw [minimum_dominant_branch_embedding_mk a P hdom,
      minimum_dominant_branch_embedding_mk a P hdom,mul_comm]
    exact hm
  have hpole : ∃ i, (w i : MinimumOrdinaryFunctionField) ∉
      Set.range (algebraMap MinimumOrdinaryPolynomial MinimumOrdinaryFunctionField) := by
    by_contra! h
    choose inverse hinverse using h
    exact (by omega : ¬ 11 ≤ n) (minimum_dominant_branch_polynomial_inverse_bound a P hdom inverse
      (fun i => ⟨w i,(hinverse i).symm,hw i⟩))
  obtain ⟨i,hi⟩ := hpole
  have hD : minimumTablePolynomialMap (D i) ≠ 0 := by
    intro hzero
    apply (hCD i).1
    apply (mem_minimum_table_ideal_iff _).mpr
    intro s
    rw [← minimum_table_polynomial_eval,hzero,map_zero]
  have hfrac : (w i : MinimumOrdinaryFunctionField) =
      algebraMap MinimumOrdinaryPolynomial MinimumOrdinaryFunctionField (minimumTablePolynomialMap (C i)) /
      algebraMap MinimumOrdinaryPolynomial MinimumOrdinaryFunctionField (minimumTablePolynomialMap (D i)) := by
    change minimumRationalTableField.val (e (c (t (C i))/c (t (D i)))) = _
    rw [map_div₀,map_div₀]
    congr 1
    · exact minimum_table_coordinate_function_field_mk _
    · exact minimum_table_coordinate_function_field_mk _
  refine ⟨w i,hi,minimumTablePolynomialMap (D i),hD,fun A B hB hf s hs hhit => ?_⟩
  obtain ⟨u,hu,hh⟩ := hhit
  have hx := minimum_branch_inverse_cross_at_point a P _ hu (C i) (D i) i (hCD i).2
  rw [show (fun l => (a l).eval (fun j => (u j : ℚ))) = _ from funext hh,
    ← minimum_table_polynomial_eval,← minimum_table_polynomial_eval] at hx
  exact ⟨u i,integral_cross_multiply_of_equal_inverse A B _ _ hB hD (hf.trans hfrac) s (u i) hs hx⟩











end FourCubes.Minimum

end
