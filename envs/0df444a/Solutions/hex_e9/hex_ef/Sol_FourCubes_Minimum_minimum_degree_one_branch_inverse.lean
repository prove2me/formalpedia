-- Prove2me | solution 1 for FourCubes.Minimum.minimum_degree_one_branch_inverse
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T22:54:26.733021+00:00
-- url     : https://prove2.me/submissions/3f743441-7296-4e03-aea2-3d0f272ec7c2

import Mathlib.Algebra.Divisibility.Units
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Prime.Int
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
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
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.Polynomial.Basic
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
import Definitions.hex_af.hex_ec.Def_FourCubesMinimum_FourCubes_MinimumBranchDegree
import Definitions.hex_15.hex_23.Def_FourCubesMinimum_FourCubes_MinimumQuadraticDescent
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
import Definitions.hex_76.hex_1e.Def_FourCubesMinimum_FourCubes_MinimumTestFunctionField
import Definitions.hex_67.hex_07.Def_FourCubesMinimum_FourCubes_MinimumGcdNormalization
import Definitions.hex_de.hex_13.Def_FourCubesMinimum_FourCubes_MinimumRationalFunctionField
import Definitions.hex_c3.hex_1b.Def_FourCubesMinimum_FourCubes_MinimumRationalTableField
import Definitions.hex_a5.hex_c3.Def_FourCubesMinimum_FourCubes_MinimumTableVariety
import Definitions.hex_eb.hex_3c.Def_FourCubesMinimum_FourCubes_MinimumBranchComponents

set_option autoImplicit false


section

namespace FourCubes.Minimum

open MvPolynomial



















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

/-- On a component of generic degree one, every parameter coordinate
is a quotient of two target polynomials. The cross-multiplied
identities hold in the component coordinate ring. -/
theorem _root_.solution {n : ℕ}
    (a : Fin 11 × Bool → MvPolynomial (Fin n) ℚ) (P : Ideal (MvPolynomial (Fin n) ℚ)) [P.IsPrime]
    (hdom : Ideal.comap (aeval a).toRingHom P = minimumTableIdeal)
    (hdegree : letI := (minimumDominantBranchEmbedding a P hdom).toRingHom.toAlgebra
      Module.finrank minimumRationalTableField (FractionRing (MinimumBranchCoordinateRing P)) = 1) :
    ∃ A D : Fin n → MinimumTableAmbientRing,
      ∀ i, D i ∉ minimumTableIdeal ∧ aeval a (A i) - aeval a (D i)*X i ∈ P := by
  let emb := minimumDominantBranchEmbedding a P hdom
  letI := emb.toRingHom.toAlgebra
  have hs : Function.Surjective emb := (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hdegree).2
  let R := MinimumBranchCoordinateRing P
  let F := FractionRing R
  let q := Ideal.Quotient.mk P
  let φ := algebraMap R F
  have hφ := IsFractionRing.injective R F
  have hrepr (i : Fin n) :
      ∃ A D : MinimumTableAmbientRing, D ∉ minimumTableIdeal ∧ aeval a A - aeval a D*X i ∈ P := by
    obtain ⟨x,hx⟩ := hs (φ (q (X i)))
    obtain ⟨u,v,hv,huv⟩ := IsFractionRing.div_surjective MinimumTableCoordinateRing
      (minimumTableCoordinateFunctionField.symm x)
    obtain ⟨A,rfl⟩ := Ideal.Quotient.mk_surjective u
    obtain ⟨D,rfl⟩ := Ideal.Quotient.mk_surjective v
    have hv0 : Ideal.Quotient.mk minimumTableIdeal D ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hv
    refine ⟨A,D,fun h => hv0 (Ideal.Quotient.eq_zero_iff_mem.mpr h),?_⟩
    have hnv : φ (q (aeval a D)) ≠ 0 := by
      rw [← minimum_dominant_branch_embedding_mk a P hdom D]
      intro h
      apply hv0
      apply (IsFractionRing.injective MinimumTableCoordinateRing (FractionRing MinimumTableCoordinateRing))
      apply minimumTableCoordinateFunctionField.injective
      apply emb.injective
      simpa only [map_zero, emb, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] using h
    have hrepr := congrArg (fun z => emb (minimumTableCoordinateFunctionField z)) huv
    simp only [map_div₀,AlgEquiv.apply_symm_apply] at hrepr
    change emb x = φ (q (X i)) at hx
    have hh : φ (q (aeval a A)) / φ (q (aeval a D)) = φ (q (X i)) := by
      simpa only [emb,minimum_dominant_branch_embedding_mk] using hrepr.trans hx
    have hm := (div_eq_iff hnv).mp hh
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    apply hφ
    rw [map_sub,map_zero,map_mul,map_sub,map_mul,mul_comm (φ (q (aeval a D))),hm,sub_self]
  choose A D hAD using hrepr
  exact ⟨A,D,hAD⟩







end FourCubes.Minimum

end
