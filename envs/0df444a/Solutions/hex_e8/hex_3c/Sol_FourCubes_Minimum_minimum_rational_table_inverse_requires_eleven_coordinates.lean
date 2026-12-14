-- Prove2me | solution 1 for FourCubes.Minimum.minimum_rational_table_inverse_requires_eleven_coordinates
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T23:07:30.490744+00:00
-- url     : https://prove2.me/submissions/aa63a8e3-0309-4369-a4c5-d6a8ef601476

import Mathlib.Algebra.Divisibility.Units
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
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
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Order.PiLex
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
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
import Theorems.hex_b0.hex_81.Thm_FourCubes_Minimum_minimum_canonical_inverse_requires_eleven_coordinates

set_option autoImplicit false


section

namespace FourCubes.Minimum

open MvPolynomial

































































































private theorem rational_table_mem_eisenstein_table (z : F) (hz : z ∈ minimumRationalTableField) :
    j z ∈ eisensteinTableField := by
  let T := eisensteinTableField
  have hshift := minimum_test_canonical_function_field f f_injective inc inc_injective
  rw [f_omega] at hshift
  have he (i : Fin 6) : inc (X (.inl i)) ∈ T := by
    change inc (X (.inl i)) ∈ eisensteinTableField
    rw [show eisensteinTableField = _ from hshift]
    exact IntermediateField.subset_adjoin _ _ (Or.inl ⟨i,rfl⟩)
  have hu (k : Fin 3) : j (minimumOrdinaryShiftedCoordinate k) ∈ T := by
    change j (minimumOrdinaryShiftedCoordinate k) ∈ eisensteinTableField
    rw [← inc_U,show eisensteinTableField = _ from hshift]
    exact IntermediateField.subset_adjoin _ _ (Or.inr ⟨k,rfl⟩)
  let δ : L := ιK (ωK - ωK^2)
  have hd : δ ≠ 0 := (map_ne_zero_iff ιK ιK.injective).mpr (sub_ne_zero.mpr omega_square_ne)
  have hpair (i j' : Fin 6)
      (hri : ordinaryRealSlot i = i) (hii : ordinaryImaginarySlot i = j')
      (hrj : ordinaryRealSlot j' = i) (hij : ordinaryImaginarySlot j' = j')
      (hωi : ordinaryPairRoot ωK i = ωK) (hωj : ordinaryPairRoot ωK j' = ωK^2) :
      j (e i) ∈ T ∧ j (e j') ∈ T := by
    have h₁ := he i
    have h₂ := he j'
    rw [inc_e, hri,hii,hωi] at h₁
    rw [inc_e, hrj,hij,hωj] at h₂
    have hb : j (e j') ∈ T := by
      have hm := T.div_mem (T.sub_mem h₁ h₂) (T.algebraMap_mem (ωK - ωK^2))
      have heq : (j (e i) + ωL*j (e j') - (j (e i) + ιK (ωK^2)*j (e j')))/δ = j (e j') := by
        apply (div_eq_iff hd).mpr
        simp only [δ,map_sub]
        ring
      exact heq ▸ hm
    have ha := T.sub_mem h₁ (T.mul_mem (T.algebraMap_mem ωK) hb)
    rw [add_sub_cancel_right] at ha
    exact ⟨ha,hb⟩
  obtain ⟨h0,h1⟩ := hpair 0 1 rfl rfl rfl rfl rfl rfl
  obtain ⟨h2,h3⟩ := hpair 2 3 rfl rfl rfl rfl rfl rfl
  obtain ⟨h4,h5⟩ := hpair 4 5 rfl rfl rfl rfl rfl rfl
  let S := (T.restrictScalars ℚ).comap rationalFunctionAlgEmbedding
  have hle : minimumRationalTableField ≤ S := by
    rw [minimum_rational_table_field]
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ (⟨i,rfl⟩ | ⟨k,rfl⟩)
    · change j (e i) ∈ T
      fin_cases i
      · exact h0
      · exact h1
      · exact h2
      · exact h3
      · exact h4
      · exact h5
    · exact hu k
  exact hle hz

/-- Once a branch has a polynomial inverse in the rational table field,
the §3 cotangent obstruction applies to the actual rational table map. -/
theorem _root_.solution {n : ℕ}
    (inverse : Fin n → MinimumOrdinaryPolynomial)
    (hfield : ∀ i, qinc (inverse i) ∈ minimumRationalTableField)
    (P : Fin 11 → Bool → MvPolynomial (Fin n) ℚ)
    (hfactor : ∀ r k, aeval inverse (P r k) = minimumTestRationalTable r k) : 11 ≤ n := by
  let σ := minimumOrdinarySubstitutionEquiv ωK omega_square_ne
  let g (i : Fin n) := σ.symm (map (Rat.castHom p2m_FourCubes_MinimumRationalTableField_K) (inverse i))
  have hg (i : Fin n) : inc (g i) = j (qinc (inverse i)) := by
    rw [minimum_ordinary_field_embedding_polynomial]
    change kinc (σ (σ.symm _)) = _
    rw [RingEquiv.apply_symm_apply]
  have heval (A : MvPolynomial (Fin n) ℚ) :
      inc (aeval g (map (Rat.castHom p2m_FourCubes_MinimumRationalTableField_K) A)) = j (qinc (aeval inverse A)) := by
    have h : (inc.comp (aeval g)).toRingHom.comp (map (Rat.castHom p2m_FourCubes_MinimumRationalTableField_K)) =
        j.comp (qinc.comp (aeval inverse).toRingHom) := by
      apply MvPolynomial.ringHom_ext
      · intro c
        change inc (aeval g (map (Rat.castHom p2m_FourCubes_MinimumRationalTableField_K) (C c))) = j (qinc (aeval inverse (C c)))
        rw [map_C,aeval_C,aeval_C,rational_cast_hom_eq,inc.commutes]
        exact (j_algebraMap c).symm
      · intro i
        change inc (aeval g (map (Rat.castHom p2m_FourCubes_MinimumRationalTableField_K) (X i))) = j (qinc (aeval inverse (X i)))
        rw [map_X,aeval_X,aeval_X,hg]
    exact DFunLike.congr_fun h A
  apply minimum_canonical_inverse_requires_eleven_coordinates f f_injective inc inc_injective g
  · intro i
    rw [hg]
    exact rational_table_mem_eisenstein_table _ (hfield i)
  · intro r
    refine ⟨map (Rat.castHom p2m_FourCubes_MinimumRationalTableField_K) (P r false) + map (Rat.castHom p2m_FourCubes_MinimumRationalTableField_K) (P r true)*C ωK,
      inc_injective ?_⟩
    rw [gcd_row_image,map_add,map_mul,map_add,map_mul,heval,heval,hfactor,hfactor,aeval_C,inc.commutes]

end FourCubes.Minimum

end
