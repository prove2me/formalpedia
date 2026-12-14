-- Prove2me | solution 1 for FourCubes.Minimum.minimum_positive_coprime_density_of_sieve
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T23:02:59.140087+00:00
-- url     : https://prove2.me/submissions/e29180e0-c77d-48ad-b658-2ed58d93f711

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
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.ChineseRemainder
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
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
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
import Definitions.hex_2e.hex_17.Def_FourCubesMinimum_FourCubes_MinimumPoleResidue
import Definitions.hex_c3.hex_1b.Def_FourCubesMinimum_FourCubes_MinimumRationalTableField
import Definitions.hex_a5.hex_c3.Def_FourCubesMinimum_FourCubes_MinimumTableVariety
import Definitions.hex_eb.hex_3c.Def_FourCubesMinimum_FourCubes_MinimumBranchComponents
import Definitions.hex_ee.hex_42.Def_FourCubesMinimum_FourCubes_MinimumTestProgression
import Definitions.hex_c0.hex_e7.Def_FourCubesMinimum_FourCubes_MinimumBranchDenominator
import Definitions.hex_da.hex_a6.Def_FourCubesMinimum_FourCubes_MinimumDensity
import Definitions.hex_04.hex_04.Def_FourCubesMinimum_FourCubes_MinimumCoprimeSieve
import Theorems.hex_5d.hex_63.Thm_FourCubes_Minimum_minimum_finite_prime_sieve_bound
import Theorems.hex_fd.hex_84.Thm_IntegerBoxSieve_uniform_product_lower_bound

set_option autoImplicit false


section

namespace FourCubes.Minimum

open MvPolynomial





private theorem mem_goodResidues_reduce
    (H : Fin 4 → MvPolynomial TestVariable ℤ) (p : ℕ) [NeZero p] (s : TestVariable → ℤ) :
    IntegerBoxSieve.reduce p s ∈ goodResidues H p ↔ ∃ j, ¬ (p : ℤ) ∣ (H j).eval s := by
  classical
  have he (j : Fin 4) : (map (Int.castRingHom (ZMod p)) (H j)).eval (IntegerBoxSieve.reduce p s) =
      ((H j).eval s : ZMod p) :=
    (eval_map _ _ _).trans (eval₂_comp (Int.castRingHom (ZMod p)) s (H j)).symm
  simp only [goodResidues,Finset.mem_filter,Finset.mem_univ,true_and,he]
  exact exists_congr (fun j => not_congr (ZMod.intCast_zmod_eq_zero_iff_dvd ((H j).eval s) p))

private theorem coprimeLocalProportion_pos_le_one (H : Fin 4 → MvPolynomial TestVariable ℤ)
    (hlocal : ∀ p : ℕ, p.Prime → ∃ s : TestVariable → ℤ, ∃ j, ¬ (p : ℤ) ∣ (H j).eval s)
    (p : ℕ) : 0 < coprimeLocalProportion H p ∧ coprimeLocalProportion H p ≤ 1 := by
  classical
  by_cases hp : p.Prime
  · letI : NeZero p := ⟨hp.ne_zero⟩
    obtain ⟨s,hs⟩ := hlocal p hp
    have hcard : (goodResidues H p).card ≤ p^15 := by
      have h := Finset.card_le_univ (goodResidues H p)
      rwa [Fintype.card_fun,ZMod.card,show Fintype.card TestVariable = 15 by decide] at h
    have hpos : 0 < (goodResidues H p).card :=
      Finset.card_pos.mpr ⟨_,(mem_goodResidues_reduce H p s).mpr hs⟩
    rw [coprimeLocalProportion,dif_pos hp]
    have hpQ : (0 : ℚ) < p := by exact_mod_cast hp.pos
    exact ⟨by positivity,(div_le_one₀ (by positivity)).mpr (by exact_mod_cast hcard)⟩
  · simp [coprimeLocalProportion,hp]













/-- The finite congruence counts and a uniform positive product reduce
the coprime-value density needed here to the local loss bound and the
large-prime tail. -/
theorem _root_.solution
    (H : Fin 4 → MvPolynomial TestVariable ℤ)
    (hlocal : ∀ p : ℕ, p.Prime → ∃ s : TestVariable → ℤ, ∃ j, ¬ (p : ℤ) ∣ (H j).eval s)
    (hloss : CoprimeLocalLossBound H) (htail : CoprimeLargePrimeTail H) :
    MinimumPositiveBoxDensity (fun s => minimumPrimePrimitive (fun j => (H j).eval s)) := by
  classical
  obtain ⟨C,hC,hCbound⟩ := hloss
  have hloss' (p : ℕ) (_ : 0 < p) : 1-coprimeLocalProportion H p ≤ C/(p : ℚ)^2 := by
    by_cases hp : p.Prime
    · exact hCbound p hp
    · simpa [coprimeLocalProportion,hp] using (show (0 : ℚ) ≤ C/(p : ℚ)^2 by positivity)
  obtain ⟨δ,hδ,hprod⟩ := IntegerBoxSieve.uniform_product_lower_bound _
    (coprimeLocalProportion_pos_le_one H hlocal) C hC hloss'
  let b := δ / 2^15
  have hb : 0 < b := by dsimp [b]; positivity
  obtain ⟨M,N₀,hN₀⟩ := htail (b/2) (by positivity)
  let P := (Finset.range (M+1)).filter Nat.Prime
  let q := ∏ p ∈ P, p
  let Good (s : TestVariable → ℤ) := minimumPrimePrimitive (fun j => (H j).eval s)
  let Small (s : TestVariable → ℤ) := ∀ p ∈ P, ∃ j, ¬ (p : ℤ) ∣ (H j).eval s
  let Tail (s : TestVariable → ℤ) := ∃ p : ℕ, M < p ∧ p.Prime ∧ ∀ j, (p : ℤ) ∣ (H j).eval s
  refine ⟨b/2,by positivity,max N₀ q,fun N hN => ?_⟩
  have hsize : b * (minimumIntegerBox N).card ≤ (minimumBoxCount Small N : ℚ) := by
    refine (mul_le_mul_of_nonneg_right ?_ (by positivity)).trans
      (minimum_finite_prime_sieve_bound H P (fun p hp => (Finset.mem_filter.mp hp).2)
        N ((le_max_right _ _).trans hN))
    exact div_le_div_of_nonneg_right (hprod P) (by positivity)
  have htailN : (minimumBoxCount Tail N : ℚ) ≤ (b/2) * (minimumIntegerBox N).card :=
    hN₀ N ((le_max_left _ _).trans hN)
  have hsub : ∀ s, Small s → Good s ∨ Tail s := by
    intro s hs
    by_cases hg : Good s
    · exact Or.inl hg
    · unfold Good minimumPrimePrimitive at hg
      push Not at hg
      obtain ⟨p,hp,hbad⟩ := hg
      refine Or.inr ⟨p,?_ ,hp,hbad⟩
      by_contra! hle
      obtain ⟨j,hj⟩ := hs p (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hp⟩)
      exact hj (hbad j)
  have hcard : minimumBoxCount Small N ≤ minimumBoxCount Good N + minimumBoxCount Tail N := by
    unfold minimumBoxCount
    refine (Finset.card_le_card (show @Finset.filter _ Small (Classical.decPred _) (minimumIntegerBox N) ⊆
      (minimumIntegerBox N).filter Good ∪ (minimumIntegerBox N).filter Tail from ?_)).trans
      (Finset.card_union_le _ _)
    intro s hs
    simp only [Finset.mem_filter,Finset.mem_union] at hs ⊢
    exact (hsub s hs.2).elim (fun h => Or.inl ⟨hs.1,h⟩) (fun h => Or.inr ⟨hs.1,h⟩)
  have hcardQ : (minimumBoxCount Small N : ℚ) ≤ minimumBoxCount Good N + minimumBoxCount Tail N := by
    exact_mod_cast hcard
  change (b/2) * (minimumIntegerBox N).card ≤ (minimumBoxCount Good N : ℚ)
  linarith



end FourCubes.Minimum

end
