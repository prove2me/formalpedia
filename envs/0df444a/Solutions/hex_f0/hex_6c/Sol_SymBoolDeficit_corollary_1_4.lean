-- Prove2me | solution 1 for SymBoolDeficit.corollary_1_4
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T21:12:05.172508+00:00
-- url     : https://prove2.me/submissions/83bcd6d8-2b74-4f02-b1a3-cd8e2e6273e7

import Mathlib
import Definitions.hex_47.hex_94.Def_SymBoolFunc_Basic
import Definitions.hex_38.hex_e7.Def_SymBoolFunc_Moments
import Definitions.hex_42.hex_d2.Def_SymBoolFunc_Cube
import Definitions.hex_87.hex_21.Def_SymBoolFunc_Multilinear
import Definitions.hex_38.hex_90.Def_SymBoolFunc_Degree
import Definitions.hex_7c.hex_80.Def_SymBoolFunc_BinomialTransform
import Definitions.hex_b0.hex_d4.Def_SymBoolFunc_DegreeMoments
import Definitions.hex_8b.hex_f0.Def_SymBoolFunc_BinomialTilt
import Definitions.hex_18.hex_a6.Def_SymBoolFunc_BinomialWeights
import Definitions.hex_71.hex_b6.Def_SymBoolFunc_Coordinates
import Definitions.hex_98.hex_4c.Def_SymBoolFunc_StandingParameters
import Definitions.hex_3f.hex_7c.Def_SymBoolFunc_HankelRank
import Definitions.hex_f8.hex_27.Def_SymBoolFunc_FiniteRecurrence
import Definitions.hex_cf.hex_7a.Def_SymBoolFunc_TwoSidedRecurrence
import Definitions.hex_97.hex_af.Def_SymBoolFunc_SequencePolynomial
import Definitions.hex_34.hex_21.Def_SymBoolFunc_MinimalPolynomial
import Definitions.hex_62.hex_9b.Def_SymBoolFunc_CircleCoefficients
import Definitions.hex_f5.hex_8c.Def_SymBoolFunc_FlatWindow
import Definitions.hex_4d.hex_bd.Def_SymBoolFunc_FlatteningPolynomial
import Definitions.hex_ea.hex_38.Def_SymBoolFunc_DeterminantSize
import Definitions.hex_e5.hex_2c.Def_SymBoolFunc_AsymptoticParameters
import Definitions.hex_f9.hex_b9.Def_SymBoolFunc_CentralRationalStructure
import Definitions.hex_f8.hex_c3.Def_SymBoolFunc_CentralRecurrenceTheorem
import Definitions.hex_ca.hex_9d.Def_SymBoolFunc_AgreementInterval
import Definitions.hex_b9.hex_ef.Def_SymBoolFunc_AnalyticCircleSeries
import Definitions.hex_62.hex_2a.Def_SymBoolFunc_Companion
import Definitions.hex_24.hex_f3.Def_SymBoolFunc_CoefficientNorm
import Definitions.hex_ab.hex_57.Def_SymBoolFunc_ConfluentProducts
import Definitions.hex_f7.hex_3d.Def_SymBoolFunc_CyclotomicFactorization
import Definitions.hex_aa.hex_09.Def_SymBoolFunc_PadicBounds
import Definitions.hex_e6.hex_69.Def_SymBoolFunc_RecurrenceArithmetic
import Definitions.hex_09.hex_6a.Def_SymBoolFunc_AngularCount
import Definitions.hex_20.hex_b5.Def_SymBoolFunc_RationalCoeff
import Definitions.hex_2f.hex_0a.Def_SymBoolFunc_CoefficientHilbertSpace
import Definitions.hex_d8.hex_a9.Def_SymBoolFunc_ModelSpace
import Definitions.hex_d4.hex_9b.Def_SymBoolFunc_GeometricTails
import Definitions.hex_07.hex_86.Def_SymBoolFunc_EndpointTest
import Definitions.hex_4f.hex_ec.Def_SymBoolFunc_Prediction
import Definitions.hex_65.hex_ad.Def_SymBoolFunc_RationalFilter
import Definitions.hex_e5.hex_8c.Def_SymBoolFunc_Separation
import Definitions.hex_8e.hex_e9.Def_SymBoolFunc_Heights
import Definitions.hex_f3.hex_33.Def_SymBoolFunc_CircleWeights
import Definitions.hex_0b.hex_01.Def_SymBoolFunc_ContourIdentity
import Definitions.hex_d4.hex_6e.Def_SymBoolFunc_AveragedRays
import Definitions.hex_c4.hex_04.Def_SymBoolFunc_AnnihilatorApprox
import Definitions.hex_b2.hex_1e.Def_SymBoolFunc_FarSector
import Definitions.hex_ae.hex_18.Def_SymBoolFunc_ElementaryEndpointTest
import Definitions.hex_4f.hex_90.Def_SymBoolFunc_EndpointComparison
import Definitions.hex_6c.hex_28.Def_SymBoolFunc_RectangleResidues
import Definitions.hex_b1.hex_b1.Def_SymBoolFunc_RootCountPairing
import Definitions.hex_c4.hex_c8.Def_SymBoolFunc_RootCountFactors
import Definitions.hex_38.hex_a8.Def_SymBoolFunc_RootCountContour
import Definitions.hex_44.hex_2b.Def_SymBoolFunc_RootCountCore
import Definitions.hex_05.hex_1d.Def_SymBoolFunc_BooleanFourier
import Definitions.hex_64.hex_30.Def_SymBoolFunc_ResilientFunctions
import Definitions.hex_5b.hex_02.Def_SymBoolDeficit_Profile
import Definitions.hex_aa.hex_cc.Def_SymBoolDeficit_Cube
import Theorems.hex_6a.hex_08.Thm_SymBoolFunc_isResilient_iff_cubeFourierCoeff
import Theorems.hex_a8.hex_37.Thm_SymBoolFunc_one_third_log_bound

section

theorem ite_eq_left {α : Sort*} {p : Prop} [Decidable p] {a b : α} (h : p) :
    (if p then a else b) = a := if_pos h

theorem ite_eq_right {α : Sort*} {p : Prop} [Decidable p] {a b : α} (h : ¬p) :
    (if p then a else b) = b := if_neg h

end

section

namespace SymBoolFunc

open Polynomial

theorem boolValue_injective {K : Type*} [Zero K] [One K] [NeZero (1 : K)] :
    Function.Injective (boolValue (K := K)) := by
  intro a b hab
  cases a <;> cases b <;> simp_all

section Interpolation

variable {K : Type*} [Field K] [CharZero K] {n : ℕ}

theorem degree_gridInterpolant_lt (H : Fin (n + 1) → K) :
    (gridInterpolant H).degree < (n + 1 : ℕ) := by
  simpa [gridInterpolant] using Lagrange.degree_interpolate_lt (s := Finset.univ) H
    (grid_injective (K := K) (n := n)).injOn

theorem natDegree_gridInterpolant_le (H : Fin (n + 1) → K) :
    (gridInterpolant H).natDegree ≤ n := by
  apply Polynomial.natDegree_le_of_degree_le
  simpa [gridInterpolant] using Lagrange.degree_interpolate_le (s := Finset.univ) H
    (grid_injective (K := K) (n := n)).injOn

theorem map_gridInterpolant {L : Type*} [Field L] [CharZero L] (f : K →+* L)
    (H : Fin (n + 1) → K) :
    (gridInterpolant H).map f = gridInterpolant (fun i => f (H i)) := by
  apply eq_gridInterpolant
  · rw [degree_map_eq_of_injective f.injective]
    exact degree_gridInterpolant_lt H
  · intro i
    simp

end Interpolation

theorem degree_le {n : ℕ} (F : Profile n) : degree F ≤ n :=
  natDegree_gridInterpolant_le _

theorem deficit_add_degree {n : ℕ} (F : Profile n) : deficit F + degree F = n :=
  Nat.sub_add_cancel (degree_le F)

theorem deficit_le_maxDeficit {n : ℕ} {F : Profile n} (hF : Nonconstant F) :
    deficit F ≤ maxDeficit n := by
  classical
  exact Finset.le_sup (f := deficit) (by simp [hF])

theorem nonconstant_interpolant_ne_const {n : ℕ} {F : Profile n} (hF : Nonconstant F)
    (c : ℚ) : interpolant F ≠ C c := by
  intro h
  obtain ⟨i, j, hij⟩ := hF
  apply hij
  apply boolValue_injective (K := ℚ)
  have hi := eval_interpolant F i
  have hj := eval_interpolant F j
  simp only [h, eval_C] at hi hj
  exact hi.symm.trans hj

theorem nonconstant_interpolant_ne_zero {n : ℕ} {F : Profile n} (hF : Nonconstant F) :
    interpolant F ≠ 0 := by
  simpa using nonconstant_interpolant_ne_const hF 0

/-- The root-count part of Lemma `lem:degree-and-moments`. -/
theorem root_count_degree_lower_bound {n : ℕ} {F : Profile n} (hF : Nonconstant F) :
    n + 1 ≤ 2 * degree F := by
  by_contra hn
  have hdeg : (interpolant F * (interpolant F - 1)).natDegree < n + 1 := by
    have hsub : (interpolant F - 1).natDegree ≤ (interpolant F).natDegree := by
      simpa using (Polynomial.natDegree_sub_le (interpolant F) 1)
    have hmul := Polynomial.natDegree_mul_le (p := interpolant F) (q := interpolant F - 1)
    dsimp [degree] at hn
    omega
  have hz : interpolant F * (interpolant F - 1) = 0 := by
    apply Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero
      (Finset.univ : Finset (Fin (n + 1))) (grid_injective (K := ℚ)).injOn
    · simp only [Finset.card_univ, Fintype.card_fin]
      exact Polynomial.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hdeg)
    · intro i _
      simp only [eval_mul, eval_sub, eval_one, eval_interpolant]
      cases F i <;> norm_num
  rcases mul_eq_zero.mp hz with h | h
  · exact nonconstant_interpolant_ne_zero hF h
  · exact nonconstant_interpolant_ne_const hF 1 (by simpa using sub_eq_zero.mp h)

end SymBoolFunc

end

section

namespace SymBoolFunc

open Finset Polynomial

section CubeCoefficients

variable {K : Type*} [Field K] [CharZero K] {n : ℕ}

/-- Evaluation of a squarefree expansion at a Boolean vertex. -/
def cubeEval (a : CubeCoefficients n K) (S : Cube n) : K := ∑ T ∈ S.powerset, a T

omit [CharZero K] in
/-- Boolean values uniquely determine the squarefree coefficients. -/
theorem cubeEval_injective : Function.Injective (cubeEval (n := n) (K := K)) := by
  intro a b hab
  funext S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    have h := congrFun hab S
    unfold cubeEval at h
    rw [← Finset.sum_erase_add _ _ (Finset.mem_powerset.mpr (Finset.Subset.refl S)),
      ← Finset.sum_erase_add _ _ (Finset.mem_powerset.mpr (Finset.Subset.refl S))] at h
    have he : ∑ T ∈ S.powerset.erase S, a T = ∑ T ∈ S.powerset.erase S, b T := by
      apply Finset.sum_congr rfl
      intro T hT
      exact ih T (Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.mem_powerset.mp (Finset.mem_erase.mp hT).2, (Finset.mem_erase.mp hT).1⟩)
    rw [he] at h
    exact add_left_cancel h

/-- Degree of the squarefree expansion, with degree zero for the zero expansion. -/
noncomputable def cubeDegree (a : CubeCoefficients n K) : ℕ := by
  classical
  exact Finset.univ.sup (fun S => if a S = 0 then 0 else S.card)

omit [CharZero K] in
theorem cubeDegree_le_iff (a : CubeCoefficients n K) (d : ℕ) :
    cubeDegree a ≤ d ↔ ∀ S, a S ≠ 0 → S.card ≤ d := by
  classical
  unfold cubeDegree
  simp only [Finset.sup_le_iff, Finset.mem_univ, forall_true_left]
  constructor
  · intro h S hS
    simpa [hS] using h S
  · intro h S
    split_ifs with hS
    · exact Nat.zero_le _
    · exact h S hS

/-- Newton coefficients assigned to each squarefree monomial of the same size. -/
noncomputable def newtonCoefficients (p : K[X]) : CubeCoefficients n K :=
  fun S => (fwdDiff (1 : K))^[S.card] p.eval 0

omit [CharZero K] in
theorem cubeEval_newtonCoefficients (p : K[X]) (S : Cube n) :
    cubeEval (newtonCoefficients p) S = p.eval (S.card : K) := by
  unfold cubeEval newtonCoefficients
  rw [Finset.sum_powerset]
  simp_rw [Finset.sum_powersetCard _ _ (fun j => (fwdDiff (1 : K))^[j] p.eval 0)]
  simpa using (shift_eq_sum_fwdDiff_iter (1 : K) p.eval S.card 0).symm

omit [CharZero K] in
theorem newtonCoefficients_eq_zero_of_degree_lt (p : K[X]) (S : Cube n)
    (h : p.natDegree < S.card) : newtonCoefficients p S = 0 := by
  unfold newtonCoefficients
  rw [Polynomial.fwdDiff_iter_eq_zero_of_degree_lt h]
  rfl

theorem newtonCoefficients_ne_zero_at_degree {p : K[X]} (hp : p ≠ 0) (S : Cube n)
    (hS : S.card = p.natDegree) : newtonCoefficients p S ≠ 0 := by
  unfold newtonCoefficients
  rw [hS, Polynomial.fwdDiff_iter_degree_eq_factorial]
  simpa using mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp)
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p.natDegree) :
      (p.natDegree.factorial : K) ≠ 0)

omit [CharZero K] in
theorem cubeDegree_newtonCoefficients_le (p : K[X]) :
    cubeDegree (newtonCoefficients (n := n) p) ≤ p.natDegree := by
  rw [cubeDegree_le_iff]
  intro S hS
  by_contra h
  exact hS (newtonCoefficients_eq_zero_of_degree_lt p S (by omega))

theorem cubeDegree_newtonCoefficients (p : K[X]) (hp : p.natDegree ≤ n) :
    cubeDegree (newtonCoefficients (n := n) p) = p.natDegree := by
  apply le_antisymm (cubeDegree_newtonCoefficients_le p)
  rcases eq_or_ne p 0 with rfl | hp0
  · simp
  · obtain ⟨S, _, hS⟩ := Finset.exists_subset_card_eq
      (s := (Finset.univ : Finset (Fin n))) (by simpa using hp)
    have hnonzero := newtonCoefficients_ne_zero_at_degree hp0 S hS
    have h := (cubeDegree_le_iff (newtonCoefficients (n := n) p)
      (cubeDegree (newtonCoefficients (n := n) p))).mp le_rfl S hnonzero
    simpa [hS] using h

/-- The profile evaluated on the Boolean cube. -/
def onCube (F : Profile n) (S : Cube n) : K :=
  boolValue (F ⟨S.card, Nat.lt_succ_of_le (by simpa using Finset.card_le_univ S)⟩)

end CubeCoefficients

end SymBoolFunc

end

section

namespace SymBoolFunc

open Finset

variable {n : ℕ}

section Polynomials

variable {K : Type*} [Field K]

/-- The zero-one coordinate vector of a Boolean vertex. -/
def cubePoint (S : Cube n) (i : Fin n) : K := if i ∈ S then 1 else 0

theorem totalDegree_cubePolynomial (a : CubeCoefficients n K) :
    (cubePolynomial a).totalDegree = cubeDegree a := by
  classical
  apply le_antisymm
  · apply MvPolynomial.totalDegree_finsetSum_le
    intro S _
    by_cases hS : a S = 0
    · simp [hS]
    · rw [MvPolynomial.totalDegree_monomial _ hS, cubeExponent_sum]
      exact (cubeDegree_le_iff a (cubeDegree a)).mp le_rfl S hS
  · rw [cubeDegree_le_iff]
    intro S hS
    have hmem : cubeExponent S ∈ (cubePolynomial a).support := by
      simpa only [MvPolynomial.mem_support_iff, coeff_cubePolynomial] using hS
    simpa using MvPolynomial.le_totalDegree hmem

theorem eval_monomial_cubePoint (d : Fin n →₀ ℕ) (c : K) (S : Cube n) :
    MvPolynomial.eval (cubePoint S) (MvPolynomial.monomial d c) =
      if d.support ⊆ S then c else 0 := by
  classical
  rw [MvPolynomial.eval_monomial]
  by_cases hd : d.support ⊆ S
  · rw [ite_eq_left hd]
    suffices d.prod (fun i e => cubePoint (K := K) S i ^ e) = 1 by simp [this]
    apply Finset.prod_eq_one
    intro i hi
    simp [cubePoint, hd hi]
  · rw [ite_eq_right hd]
    obtain ⟨i, hi, hni⟩ := Finset.not_subset.mp hd
    have hdi : d i ≠ 0 := Finsupp.mem_support_iff.mp hi
    have hz : d.prod (fun i e => cubePoint (K := K) S i ^ e) = 0 := by
      apply Finset.prod_eq_zero hi
      simp [cubePoint, hni, hdi]
    simp [hz]

theorem eval_cubePolynomial (a : CubeCoefficients n K) (S : Cube n) :
    MvPolynomial.eval (cubePoint S) (cubePolynomial a) = cubeEval a S := by
  classical
  simp only [cubePolynomial, map_sum, eval_monomial_cubePoint, cubeExponent_support]
  rw [← Finset.sum_filter]
  have hsets : Finset.univ.filter (fun T : Cube n => T ⊆ S) = S.powerset := by
    ext T
    simp
  rw [hsets]
  rfl

/-- Coefficients after replacing every positive monomial exponent by one. -/
noncomputable def multilinearCoefficients (p : MvPolynomial (Fin n) K) :
    CubeCoefficients n K :=
  fun S => ∑ d ∈ p.support, if d.support = S then p.coeff d else 0

theorem cubeEval_multilinearCoefficients (p : MvPolynomial (Fin n) K) (S : Cube n) :
    cubeEval (multilinearCoefficients p) S = MvPolynomial.eval (cubePoint S) p := by
  classical
  unfold cubeEval multilinearCoefficients
  rw [Finset.sum_comm]
  conv_rhs => rw [p.as_sum, map_sum]
  apply Finset.sum_congr rfl
  intro d _
  rw [eval_monomial_cubePoint]
  simp [Finset.sum_ite_eq, Finset.mem_powerset]

theorem cubeDegree_multilinearCoefficients_le (p : MvPolynomial (Fin n) K) :
    cubeDegree (multilinearCoefficients p) ≤ p.totalDegree := by
  classical
  rw [cubeDegree_le_iff]
  intro S hS
  obtain ⟨d, hd, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS
  have heq : d.support = S := by
    by_contra h
    exact hne (ite_eq_right h)
  rw [← heq]
  calc
    d.support.card = ∑ i ∈ d.support, (1 : ℕ) := by simp
    _ ≤ ∑ i ∈ d.support, d i := Finset.sum_le_sum fun i hi =>
      Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
    _ ≤ p.totalDegree := MvPolynomial.le_totalDegree hd

/-- Every polynomial representation has degree at least that of the unique squarefree array. -/
theorem cubeDegree_le_of_representation (a : CubeCoefficients n K)
    (p : MvPolynomial (Fin n) K)
    (hp : ∀ S, MvPolynomial.eval (cubePoint S) p = cubeEval a S) :
    cubeDegree a ≤ p.totalDegree := by
  have heq : multilinearCoefficients p = a := by
    apply cubeEval_injective
    funext S
    rw [cubeEval_multilinearCoefficients, hp]
  rw [← heq]
  exact cubeDegree_multilinearCoefficients_le p

/-- Real interpolation of a Boolean profile. -/
noncomputable def realInterpolant (F : Profile n) : Polynomial ℝ :=
  gridInterpolant (fun i => boolValue (K := ℝ) (F i))

theorem realInterpolant_eq_map (F : Profile n) :
    realInterpolant F = (interpolant F).map (algebraMap ℚ ℝ) := by
  rw [realInterpolant, interpolant, map_gridInterpolant]
  congr 1
  funext i
  cases F i <;> simp [boolValue]

theorem natDegree_realInterpolant (F : Profile n) :
    (realInterpolant F).natDegree = degree F := by
  rw [realInterpolant_eq_map, Polynomial.natDegree_map]
  rfl

/-- Minimality over all real polynomials, the lower direction of the degree correspondence. -/
theorem degree_le_of_real_representation (F : Profile n) (p : MvPolynomial (Fin n) ℝ)
    (hp : ∀ S, MvPolynomial.eval (cubePoint S) p = onCube (K := ℝ) F S) :
    degree F ≤ p.totalDegree := by
  have hdegree : cubeDegree (newtonCoefficients (n := n) (realInterpolant F)) = degree F := by
    rw [cubeDegree_newtonCoefficients _ (by rw [natDegree_realInterpolant]; exact degree_le F),
      natDegree_realInterpolant]
  rw [← hdegree]
  apply cubeDegree_le_of_representation _ p
  intro S
  rw [hp, cubeEval_newtonCoefficients]
  simpa [realInterpolant, onCube] using (eval_gridInterpolant
    (fun i : Fin (n + 1) => boolValue (K := ℝ) (F i))
    ⟨S.card, Nat.lt_succ_of_le (by simpa using Finset.card_le_univ S)⟩).symm

/-- A real multilinear representation attaining the profile's degree. -/
theorem exists_real_representation_degree_eq (F : Profile n) :
    ∃ p : MvPolynomial (Fin n) ℝ,
      (∀ S, MvPolynomial.eval (cubePoint S) p = onCube (K := ℝ) F S) ∧
      p.totalDegree = degree F := by
  refine ⟨cubePolynomial (newtonCoefficients (realInterpolant F)), ?_, ?_⟩
  · intro S
    rw [eval_cubePolynomial, cubeEval_newtonCoefficients]
    simpa [realInterpolant, onCube] using eval_gridInterpolant
      (fun i : Fin (n + 1) => boolValue (K := ℝ) (F i))
      ⟨S.card, Nat.lt_succ_of_le (by simpa using Finset.card_le_univ S)⟩
  · rw [totalDegree_cubePolynomial,
      cubeDegree_newtonCoefficients _ (by rw [natDegree_realInterpolant]; exact degree_le F),
      natDegree_realInterpolant]

end Polynomials

end SymBoolFunc

end

section

namespace SymBoolFunc

open Finset

variable {n : ℕ}

/-- Evaluation on the Boolean cube as a linear operator on coefficient arrays. -/
noncomputable def cubeEvalLinear : CubeCoefficients n ℝ →ₗ[ℝ] (Cube n → ℝ) where
  toFun := cubeEval
  map_add' a b := by ext S; simp [cubeEval, Finset.sum_add_distrib]
  map_smul' c a := by ext S; simp [cubeEval, Finset.mul_sum]

theorem exists_polynomial_representation (f : Cube n → ℝ) :
    ∃ p : MvPolynomial (Fin n) ℝ, ∀ S, MvPolynomial.eval (cubePoint S) p = f S := by
  obtain ⟨a, ha⟩ := (LinearMap.surjective_of_injective
    (f := cubeEvalLinear) cubeEval_injective) f
  refine ⟨cubePolynomial a, fun S => ?_⟩
  rw [eval_cubePolynomial]
  exact congrFun ha S

/-- Exact real polynomial degree, minimizing over every polynomial representation. -/
noncomputable def exactRealDegree (f : Cube n → ℝ) : ℕ :=
  sInf {d | ∃ p : MvPolynomial (Fin n) ℝ,
    (∀ S, MvPolynomial.eval (cubePoint S) p = f S) ∧ p.totalDegree = d}

theorem exactRealDegree_attained (f : Cube n → ℝ) :
    ∃ p : MvPolynomial (Fin n) ℝ,
      (∀ S, MvPolynomial.eval (cubePoint S) p = f S) ∧ p.totalDegree = exactRealDegree f := by
  let A : Set ℕ := {d | ∃ p : MvPolynomial (Fin n) ℝ,
    (∀ S, MvPolynomial.eval (cubePoint S) p = f S) ∧ p.totalDegree = d}
  have hA : A.Nonempty := by
    obtain ⟨p, hp⟩ := exists_polynomial_representation f
    exact ⟨p.totalDegree, p, hp, rfl⟩
  exact Nat.sInf_mem hA

theorem exactRealDegree_le (f : Cube n → ℝ) (p : MvPolynomial (Fin n) ℝ)
    (hp : ∀ S, MvPolynomial.eval (cubePoint S) p = f S) :
    exactRealDegree f ≤ p.totalDegree := Nat.sInf_le ⟨p, hp, rfl⟩

/-- The degree correspondence asserted in Lemma `lem:degree-and-moments`. -/
theorem exactRealDegree_onCube (F : Profile n) :
    exactRealDegree (onCube (K := ℝ) F) = degree F := by
  apply le_antisymm
  · obtain ⟨p, hp, hd⟩ := exists_real_representation_degree_eq F
    rw [← hd]
    exact exactRealDegree_le _ p hp
  · obtain ⟨p, hp, hd⟩ := exactRealDegree_attained (onCube (K := ℝ) F)
    rw [← hd]
    exact degree_le_of_real_representation F p hp

/-- Symmetry means dependence only on Hamming weight. -/
def Symmetric (f : Cube n → Bool) : Prop :=
  ∀ S T, S.card = T.card → f S = f T

/-- The weight profile of a symmetric Boolean function. -/
noncomputable def profileOfFunction (f : Cube n → Bool) : Profile n :=
  fun k => f (weightVertex k)

theorem onCube_profileOfFunction {f : Cube n → Bool} (hf : Symmetric f) :
    onCube (K := ℝ) (profileOfFunction f) = fun S => boolValue (f S) := by
  funext S
  unfold onCube profileOfFunction
  congr 1
  exact hf _ _ (card_weightVertex _)

theorem nonconstant_profileOfFunction {f : Cube n → Bool} (hf : Symmetric f)
    (hne : ∃ S T, f S ≠ f T) : Nonconstant (profileOfFunction f) := by
  obtain ⟨S, T, hST⟩ := hne
  let s : Fin (n + 1) := ⟨S.card, Nat.lt_succ_of_le (by simpa using S.card_le_univ)⟩
  let t : Fin (n + 1) := ⟨T.card, Nat.lt_succ_of_le (by simpa using T.card_le_univ)⟩
  refine ⟨s, t, ?_⟩
  simpa [profileOfFunction, hf (weightVertex s) S (card_weightVertex s),
    hf (weightVertex t) T (card_weightVertex t)] using hST

end SymBoolFunc

end

section

namespace SymBoolFunc

open Filter Polynomial

/-- Theorem `thm:one-third-degree-bound` for profiles: every nonconstant profile on `0..n` has
interpolation degree at least `n - C n^{1/3} (log n)^{2/3}`. -/
theorem one_third_log_degree_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ F : Profile n, Nonconstant F →
      (n : ℝ) - C * (n : ℝ) ^ (1 / 3 : ℝ) * Real.log n ^ (2 / 3 : ℝ) ≤ degree F := by
  obtain ⟨C, hC, hb⟩ := one_third_log_bound
  refine ⟨C, hC, fun n hn F hF ↦ ?_⟩
  have h1 : (deficit F : ℝ) ≤ maxDeficit n := by exact_mod_cast deficit_le_maxDeficit hF
  have h2 : (deficit F : ℝ) + degree F = n := by exact_mod_cast deficit_add_degree F
  linarith [hb n hn]

end SymBoolFunc

end

section

namespace SymBoolFunc

open Finset

variable {n : ℕ}

theorem cubeCharacter_compl (S X : Cube n) :
    cubeCharacter univ X * cubeCharacter S X = cubeCharacter Sᶜ X := by
  have he := prod_mul_prod_compl S (signedCoordinate X)
  change cubeCharacter S X * cubeCharacter Sᶜ X = cubeCharacter univ X at he
  rw [← he]
  calc
    _ = cubeCharacter S X ^ 2 * cubeCharacter Sᶜ X := by ring
    _ = _ := by rw [cubeCharacter_sq, one_mul]

/-- Orthogonality with characters indexed by all subsets. -/
theorem cubeCharacter_kernel (X Y : Cube n) :
    (∑ S : Cube n, cubeCharacter S X * cubeCharacter S Y) =
      if X = Y then (2 : ℝ) ^ n else 0 := by
  classical
  have he := prod_one_add (s := (univ : Finset (Fin n)))
    (f := fun i ↦ signedCoordinate X i * signedCoordinate Y i)
  simp only [powerset_univ, prod_mul_distrib] at he
  change (∏ i : Fin n, (1 + signedCoordinate X i * signedCoordinate Y i)) =
    ∑ S : Cube n, cubeCharacter S X * cubeCharacter S Y at he
  rw [← he]
  by_cases hXY : X = Y
  · subst Y
    simp only [← sq, signedCoordinate_sq, one_add_one_eq_two, prod_const,
      card_univ, Fintype.card_fin, ite_true]
  · rw [ite_eq_right hXY]
    have hex : ∃ i, ¬(i ∈ X ↔ i ∈ Y) := by
      by_contra h
      push Not at h
      exact hXY (Finset.ext h)
    obtain ⟨i, hi⟩ := hex
    apply prod_eq_zero (mem_univ i)
    unfold signedCoordinate
    by_cases hx : i ∈ X <;> by_cases hy : i ∈ Y <;> simp_all

/-- The normalized Fourier expansion recovers every real-valued function on the cube. -/
theorem cubeFourier_inversion (f : Cube n → ℝ) (X : Cube n) :
    (∑ S : Cube n, cubeFourierCoeff f S * cubeCharacter S X) = f X := by
  classical
  calc
    _ = ((2 : ℝ) ^ n)⁻¹ *
        ∑ Y : Cube n, f Y * (∑ S : Cube n, cubeCharacter S Y * cubeCharacter S X) := by
      simp only [cubeFourierCoeff, mul_assoc, mul_sum, sum_mul]
      rw [sum_comm]
    _ = ((2 : ℝ) ^ n)⁻¹ * ∑ Y : Cube n, f Y *
        (if Y = X then (2 : ℝ) ^ n else 0) := by simp only [cubeCharacter_kernel]
    _ = f X := by simp; field_simp

/-- Multiplication by full parity complements the Fourier support. -/
theorem cubeFourierCoeff_parity_mul (f : Cube n → ℝ) (S : Cube n) :
    cubeFourierCoeff (fun X ↦ cubeCharacter univ X * f X) S = cubeFourierCoeff f Sᶜ := by
  unfold cubeFourierCoeff
  congr 1
  apply sum_congr rfl
  intro X _
  rw [show cubeCharacter univ X * f X * cubeCharacter S X =
    f X * (cubeCharacter univ X * cubeCharacter S X) by ring, cubeCharacter_compl]

end SymBoolFunc

end

section

namespace SymBoolFunc

open Finset MvPolynomial

variable {n : ℕ}

noncomputable def characterPolynomial (S : Cube n) : MvPolynomial (Fin n) ℝ :=
  ∏ i ∈ S, (1 + C (-2) * X i)

theorem eval_characterPolynomial (S V : Cube n) :
    eval (cubePoint V) (characterPolynomial S) = cubeCharacter S V := by
  simp only [characterPolynomial, map_prod, map_add, map_one, map_mul, eval_C, eval_X,
    cubeCharacter]
  apply prod_congr rfl
  intro i _
  unfold cubePoint signedCoordinate
  split_ifs <;> norm_num

theorem totalDegree_characterPolynomial_le (S : Cube n) :
    (characterPolynomial S).totalDegree ≤ S.card := by
  apply (totalDegree_finsetProd S _).trans
  calc
    _ ≤ ∑ _i ∈ S, (1 : ℕ) := by
      apply sum_le_sum
      intro i _
      apply (totalDegree_add _ _).trans
      apply max_le
      · simp
      · exact (totalDegree_mul _ _).trans (by simp)
    _ = _ := by simp

noncomputable def cubeFourierPolynomial (f : Cube n → ℝ) : MvPolynomial (Fin n) ℝ :=
  ∑ S : Cube n, C (cubeFourierCoeff f S) * characterPolynomial S

theorem eval_cubeFourierPolynomial (f : Cube n → ℝ) (V : Cube n) :
    eval (cubePoint V) (cubeFourierPolynomial f) = f V := by
  simp only [cubeFourierPolynomial, map_sum, map_mul, eval_C, eval_characterPolynomial]
  exact cubeFourier_inversion f V

theorem totalDegree_cubeFourierPolynomial_le (f : Cube n → ℝ) :
    (cubeFourierPolynomial f).totalDegree ≤ cubeDegree (cubeFourierCoeff f) := by
  classical
  apply totalDegree_finsetSum_le
  intro S _
  by_cases hS : cubeFourierCoeff f S = 0
  · simp [hS]
  · calc
      _ ≤ (C (cubeFourierCoeff f S) : MvPolynomial (Fin n) ℝ).totalDegree +
          (characterPolynomial S).totalDegree := totalDegree_mul _ _
      _ = (characterPolynomial S).totalDegree := by simp
      _ ≤ S.card := totalDegree_characterPolynomial_le S
      _ ≤ _ := (cubeDegree_le_iff _ _).mp le_rfl S hS

theorem exactRealDegree_affine_le_fourier (f : Cube n → ℝ) (a b : ℝ) :
    exactRealDegree (fun V ↦ a + b * f V) ≤ cubeDegree (cubeFourierCoeff f) := by
  let p : MvPolynomial (Fin n) ℝ := C a + C b * cubeFourierPolynomial f
  apply (exactRealDegree_le _ p (by intro V; simp [p, eval_cubeFourierPolynomial])).trans
  apply (totalDegree_add _ _).trans
  apply max_le
  · simp
  · apply (totalDegree_mul _ _).trans
    simpa using totalDegree_cubeFourierPolynomial_le f

/-- An affine Boolean encoding of a nonconstant sign function has a large Fourier support. -/
theorem exists_large_fourier_support {F : Profile n} (hF : Nonconstant F) (f : Cube n → ℝ)
    (hf : ∀ V, onCube (K := ℝ) F V = (1 + f V) / 2) :
    ∃ S : Cube n, cubeFourierCoeff f S ≠ 0 ∧ degree F ≤ S.card := by
  classical
  have hd : 0 < degree F := by have := root_count_degree_lower_bound hF; omega
  have hdeg : degree F ≤ cubeDegree (cubeFourierCoeff f) := by
    rw [← exactRealDegree_onCube F]
    have he : onCube (K := ℝ) F = fun V ↦ 1 / 2 + (1 / 2 : ℝ) * f V := by
      funext V
      rw [hf]
      ring
    rw [he]
    exact exactRealDegree_affine_le_fourier f (1 / 2) (1 / 2)
  obtain ⟨S, _, hS⟩ := (Finset.le_sup_iff hd).mp hdeg
  refine ⟨S, ?_, ?_⟩
  · by_contra he
    simp only [he, ite_true] at hS
    omega
  · split_ifs at hS <;> omega

end SymBoolFunc

end

section

namespace SymBoolFunc

open Finset

variable {n : ℕ}

noncomputable def signEncoding (f : Cube n → ℝ) : Cube n → Bool := fun V ↦ decide (f V = 1)

theorem signEncoding_value (f : Cube n → ℝ) (hf : ∀ V, f V = -1 ∨ f V = 1) (V : Cube n) :
    boolValue (K := ℝ) (signEncoding f V) = (1 + f V) / 2 := by
  rcases hf V with h | h <;> norm_num [signEncoding, h, boolValue]

theorem signEncoding_symmetric {f : Cube n → ℝ}
    (hf : ∀ V W, V.card = W.card → f V = f W) : Symmetric (signEncoding f) := by
  intro V W hVW
  simp only [signEncoding, hf V W hVW]

theorem cubeCharacter_sign (S V : Cube n) : cubeCharacter S V = 1 ∨ cubeCharacter S V = -1 :=
  sq_eq_one_iff.mp (cubeCharacter_sq S V)

theorem parity_mul_sign {u : Cube n → ℝ} (hu : ∀ V, u V = -1 ∨ u V = 1) (V : Cube n) :
    cubeCharacter univ V * u V = -1 ∨ cubeCharacter univ V * u V = 1 := by
  rcases cubeCharacter_sign univ V with h | h <;> rcases hu V with hv | hv <;> simp [h, hv]

theorem parity_mul_involutive (u : Cube n → ℝ) (V : Cube n) :
    cubeCharacter univ V * (cubeCharacter univ V * u V) = u V := by
  rw [← mul_assoc, ← sq, cubeCharacter_sq, one_mul]

theorem parity_signEncoding_nonconstant {u : Cube n → ℝ}
    (hu : ∀ V, u V = -1 ∨ u V = 1)
    (hne : u ≠ fun V ↦ cubeCharacter univ V)
    (hne' : u ≠ fun V ↦ -cubeCharacter univ V) :
    ∃ V W, signEncoding (fun S ↦ cubeCharacter univ S * u S) V ≠
      signEncoding (fun S ↦ cubeCharacter univ S * u S) W := by
  let v : Cube n → ℝ := fun V ↦ cubeCharacter univ V * u V
  have hv : ∀ V, v V = -1 ∨ v V = 1 := parity_mul_sign hu
  by_contra hc
  push Not at hc
  have hconst (V : Cube n) : v V = v ∅ := by
    have he := congrArg (boolValue (K := ℝ)) (hc V ∅)
    rw [signEncoding_value v hv V, signEncoding_value v hv ∅] at he
    linarith
  rcases hv ∅ with hm | hp
  · apply hne'
    funext V
    have he := parity_mul_involutive u V
    change cubeCharacter univ V * v V = u V at he
    rw [hconst, hm] at he
    linarith
  · apply hne
    funext V
    have he := parity_mul_involutive u V
    change cubeCharacter univ V * v V = u V at he
    rw [hconst, hp] at he
    linarith

/-- Outside parity and its negative, the degree bound at size `n` gives a nonzero
Fourier coefficient on a small set. -/
theorem exists_small_fourier_support {B : ℝ}
    (hdeg : ∀ F : Profile n, Nonconstant F → (n : ℝ) - B ≤ degree F)
    {u : Cube n → ℝ}
    (hu : ∀ V, u V = -1 ∨ u V = 1)
    (hsym : ∀ V W, V.card = W.card → u V = u W)
    (hne : u ≠ fun V ↦ cubeCharacter univ V)
    (hne' : u ≠ fun V ↦ -cubeCharacter univ V) :
    ∃ S : Cube n, cubeFourierCoeff u S ≠ 0 ∧ (S.card : ℝ) ≤ B := by
  let v : Cube n → ℝ := fun V ↦ cubeCharacter univ V * u V
  let f := signEncoding v
  have hv : ∀ V, v V = -1 ∨ v V = 1 := parity_mul_sign hu
  have hf : Symmetric f := signEncoding_symmetric (by
    intro V W hVW
    dsimp [v]
    rw [cubeCharacter_univ, cubeCharacter_univ, hVW, hsym V W hVW])
  have hfn : ∃ V W, f V ≠ f W := parity_signEncoding_nonconstant hu hne hne'
  let F := profileOfFunction f
  have hF : Nonconstant F := nonconstant_profileOfFunction hf hfn
  have hencode (V : Cube n) : onCube (K := ℝ) F V = (1 + v V) / 2 := by
    rw [show onCube (K := ℝ) F = (fun V ↦ boolValue (f V)) from onCube_profileOfFunction hf]
    exact signEncoding_value v hv V
  obtain ⟨T, hT, hd⟩ := exists_large_fourier_support hF v hencode
  refine ⟨Tᶜ, ?_, ?_⟩
  · rw [← cubeFourierCoeff_parity_mul]
    exact hT
  · have hb := hdeg F hF
    have hcard : Tᶜ.card + T.card = n := by simp
    have hcardR : (Tᶜ.card : ℝ) + T.card = n := by exact_mod_cast hcard
    have hdR : (degree F : ℝ) ≤ T.card := Nat.cast_le.mpr hd
    linarith

end SymBoolFunc

end

section

namespace SymBoolFunc

open Finset

variable {n : ℕ}

/-- Corollary `cor:resilient-functions`. -/
theorem symmetric_resilient_eq_parity :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ t : ℕ,
      C * (n : ℝ) ^ (1 / 3 : ℝ) * Real.log n ^ (2 / 3 : ℝ) ≤ t → t ≤ n → ∀ u : Cube n → ℝ,
      (∀ V, u V = -1 ∨ u V = 1) →
      (∀ V W, V.card = W.card → u V = u W) →
      IsResilient t u →
      u = (fun V ↦ cubeCharacter univ V) ∨ u = (fun V ↦ -cubeCharacter univ V) := by
  obtain ⟨C, hC, hdeg⟩ := one_third_log_degree_bound
  refine ⟨C, hC, ?_⟩
  intro n hn t ht htn u hu hsym hres
  by_contra hc
  push Not at hc
  obtain ⟨S, hS, hcard⟩ := exists_small_fourier_support (hdeg n hn) hu hsym hc.1 hc.2
  apply hS
  apply (isResilient_iff_cubeFourierCoeff htn u).mp hres
  exact_mod_cast hcard.trans ht

end SymBoolFunc

end

section

namespace SymBoolFunc

namespace Paper

open Polynomial Finset Filter

/-- Corollary `cor:resilient-functions`. There is an absolute constant `C > 0` such that, for
every positive integer `n` and every integer `t` with `C n^{1/3} (log n)^{2/3} ≤ t ≤ n`, every
symmetric `t`-resilient Boolean function `f` on `n` variables (it stays balanced after any `t` of
its inputs are fixed) has sign form `2f - 1` equal to `χ_[n]` or `-χ_[n]`. -/
theorem resilient_functions :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ t : ℕ,
      C * (n : ℝ) ^ (1 / 3 : ℝ) * Real.log n ^ (2 / 3 : ℝ) ≤ t → t ≤ n →
      ∀ f : Cube n → Bool, Symmetric f →
      (∀ S : Cube n, S.card = t → ∀ a ∈ S.powerset,
        (univ.filter (fun V ↦ V ∩ S = a ∧ f V = true)).card =
          (univ.filter (fun V ↦ V ∩ S = a ∧ f V = false)).card) →
      (fun V ↦ 2 * boolValue (K := ℝ) (f V) - 1) = (fun V ↦ cubeCharacter univ V) ∨
        (fun V ↦ 2 * boolValue (K := ℝ) (f V) - 1) = (fun V ↦ -cubeCharacter univ V) := by
  obtain ⟨C, hC, h⟩ := symmetric_resilient_eq_parity
  refine ⟨C, hC, fun n hn t ht htn f hf hres ↦ h n hn t ht htn _ ?_ ?_ ?_⟩
  · intro V
    cases f V <;> norm_num [boolValue]
  · intro V W hVW
    simp only [hf V W hVW]
  · intro S hS a ha
    rw [← sum_filter_add_sum_filter_not _ (fun V ↦ f V = true), filter_filter, filter_filter]
    have h1 : ∀ V ∈ univ.filter (fun V ↦ V ∩ S = a ∧ f V = true),
        2 * boolValue (K := ℝ) (f V) - 1 = 1 := by
      intro V hV
      rw [(mem_filter.mp hV).2.2]
      norm_num [boolValue]
    have h2 : ∀ V ∈ univ.filter (fun V ↦ V ∩ S = a ∧ ¬f V = true),
        2 * boolValue (K := ℝ) (f V) - 1 = -1 := by
      intro V hV
      have hfV := (mem_filter.mp hV).2.2
      rw [Bool.not_eq_true] at hfV
      rw [hfV]
      norm_num [boolValue]
    rw [sum_congr rfl h1, sum_congr rfl h2, sum_const, sum_const]
    simp only [Bool.not_eq_true, nsmul_eq_mul, mul_one, mul_neg, hres S hS a ha]
    ring

end Paper

end SymBoolFunc

end

section

namespace SymBoolDeficit.Bridge

open Finset Polynomial

theorem character_eq {n : ℕ} (S x : Cube n) :
    SymBoolDeficit.character S x = SymBoolFunc.cubeCharacter S x := by
  classical
  unfold SymBoolDeficit.character SymBoolFunc.cubeCharacter SymBoolFunc.signedCoordinate
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
    Finset.filter_mem_eq_inter]

theorem parity_eq {n : ℕ} : (SymBoolDeficit.parity : Cube n → ℝ) =
    fun x ↦ SymBoolFunc.cubeCharacter univ x := funext fun x ↦ character_eq _ _

theorem corollary_1_4__sol :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ t : ℕ,
      C * (n : ℝ) ^ (1 / 3 : ℝ) * Real.log n ^ (2 / 3 : ℝ) ≤ t → t ≤ n →
      ∀ f : Cube n → Bool, IsSymmetric f → IsResilient t f →
        signForm f = parity ∨ signForm f = (fun x => -parity x) := by
  obtain ⟨C, hC, h⟩ := SymBoolFunc.Paper.resilient_functions
  refine ⟨C, hC, fun n hn t ht htn f hf hres ↦ ?_⟩
  rw [parity_eq]
  exact h n hn t ht htn f hf hres

end SymBoolDeficit.Bridge

end

theorem solution : type_of% @SymBoolDeficit.Bridge.corollary_1_4__sol := @SymBoolDeficit.Bridge.corollary_1_4__sol
