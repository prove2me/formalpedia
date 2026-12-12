-- Prove2me | solution 1 for SymBoolDeficit.lemma_3_1
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T20:49:17.071891+00:00
-- url     : https://prove2.me/submissions/8ebce5a5-5800-4f49-9896-7cfa0a7f8f79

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

section

theorem ite_eq_left {α : Sort*} {p : Prop} [Decidable p] {a b : α} (h : p) :
    (if p then a else b) = a := if_pos h

theorem ite_eq_right {α : Sort*} {p : Prop} [Decidable p] {a b : α} (h : ¬p) :
    (if p then a else b) = b := if_neg h

end

section

namespace SymBoolFunc

open Polynomial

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

theorem gridInterpolant_eq_zero_iff (H : Fin (n + 1) → K) :
    gridInterpolant H = 0 ↔ ∀ i, H i = 0 := by
  constructor
  · intro h i
    simpa [h] using (eval_gridInterpolant H i).symm
  · intro h
    have : H = fun _ => 0 := funext h
    simp [this]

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

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Finset

variable {K : Type*} [Field K] [CharZero K]

/-- Alternating binomial pairing with a polynomial. -/
def alternatingSum (n : ℕ) (p : K[X]) : K :=
  ∑ k ∈ range (n + 1), (-1 : K) ^ k * (n.choose k : K) * p.eval (k : K)

omit [CharZero K] in
private theorem sign_reverse {n k : ℕ} (hk : k ≤ n) :
    (-1 : K) ^ n * (-1 : K) ^ (n - k) = (-1 : K) ^ k := by
  calc
    (-1 : K) ^ n * (-1 : K) ^ (n - k) =
        ((-1 : K) ^ (n - k) * (-1 : K) ^ k) * (-1 : K) ^ (n - k) := by
      congr 1
      rw [← pow_add, Nat.sub_add_cancel hk]
    _ = ((-1 : K) * (-1 : K)) ^ (n - k) * (-1 : K) ^ k := by
      rw [mul_pow]
      ring
    _ = (-1 : K) ^ k := by simp

omit [CharZero K] in
theorem alternatingSum_eq_forwardDiff (n : ℕ) (p : K[X]) :
    alternatingSum n p = (-1 : K) ^ n * (fwdDiff (1 : K))^[n] p.eval 0 := by
  rw [fwdDiff_iter_eq_sum_shift, Finset.mul_sum]
  unfold alternatingSum
  apply Finset.sum_congr rfl
  intro k hk
  simp only [zero_add, nsmul_one, zsmul_eq_mul, Int.cast_mul, Int.cast_pow,
    Int.cast_neg, Int.cast_one, Int.cast_natCast]
  rw [← mul_assoc, ← mul_assoc, sign_reverse (Nat.le_of_lt_succ (mem_range.mp hk))]

omit [CharZero K] in
theorem alternatingSum_eq_zero_of_degree_lt {n : ℕ} {p : K[X]}
    (hp : p.degree < n) : alternatingSum n p = 0 := by
  rcases eq_or_ne p 0 with rfl | hp0
  · simp [alternatingSum]
  · rw [alternatingSum_eq_forwardDiff,
      Polynomial.fwdDiff_iter_eq_zero_of_degree_lt
        ((Polynomial.natDegree_lt_iff_degree_lt hp0).mpr hp)]
    simp

omit [CharZero K] in
theorem alternatingSum_top (p : K[X]) :
    alternatingSum p.natDegree p =
      (-1 : K) ^ p.natDegree * p.leadingCoeff * (p.natDegree.factorial : K) := by
  rw [alternatingSum_eq_forwardDiff, Polynomial.fwdDiff_iter_degree_eq_factorial]
  simp [mul_assoc]

theorem alternatingSum_ne_zero_of_natDegree_eq {n : ℕ} {p : K[X]}
    (hp : p ≠ 0) (hd : p.natDegree = n) : alternatingSum n p ≠ 0 := by
  rw [← hd, alternatingSum_top]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    (leadingCoeff_ne_zero.mpr hp)) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

theorem moment_eq_alternatingSum {n : ℕ} (H : Fin (n + 1) → K) (j : ℕ) :
    moment H j = alternatingSum n (X ^ j * gridInterpolant H) := by
  unfold moment alternatingSum
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro k _
  simp [eval_mul, eval_pow, mul_assoc]

theorem moment_eq_zero_of_degree_add_lt {n j : ℕ} (H : Fin (n + 1) → K)
    (h : (gridInterpolant H).natDegree + j < n) : moment H j = 0 := by
  rw [moment_eq_alternatingSum]
  apply alternatingSum_eq_zero_of_degree_lt
  have hd : (X ^ j * gridInterpolant H).natDegree < n := by
    have := natDegree_mul_le (p := (X : K[X]) ^ j) (q := gridInterpolant H)
    simp only [natDegree_X_pow] at this
    omega
  exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hd)

/-- The first nonzero moment of nonzero interpolated data. -/
theorem first_nonzero_moment {n : ℕ} (H : Fin (n + 1) → K)
    (hH : gridInterpolant H ≠ 0) :
    moment H (n - (gridInterpolant H).natDegree) ≠ 0 := by
  rw [moment_eq_alternatingSum]
  apply alternatingSum_ne_zero_of_natDegree_eq
  · exact mul_ne_zero (pow_ne_zero _ X_ne_zero) hH
  · rw [natDegree_mul (pow_ne_zero _ X_ne_zero) hH, natDegree_X_pow]
    exact Nat.sub_add_cancel (natDegree_gridInterpolant_le H)

/-- Lemma `lem:degree-and-moments`, with strict degree inequality to handle `r = n + 1`. -/
theorem moments_vanish_iff_degree_lt {n r : ℕ} (hr : r ≤ n + 1)
    (H : Fin (n + 1) → K) :
    (∀ j < r, moment H j = 0) ↔ (gridInterpolant H).degree < (n + 1 - r : ℕ) := by
  rcases eq_or_ne (gridInterpolant H) 0 with hH | hH
  · have hvalues := (gridInterpolant_eq_zero_iff H).mp hH
    simp [hH, moment, hvalues]
  · rw [← natDegree_lt_iff_degree_lt hH]
    constructor
    · intro hm
      have hn := natDegree_gridInterpolant_le H
      have hfirst := first_nonzero_moment H hH
      by_contra hd
      exact hfirst (hm _ (by omega))
    · intro hd j hj
      exact moment_eq_zero_of_degree_add_lt H (by omega)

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

end SymBoolFunc

end

section

namespace SymBoolDeficit.Bridge

open Finset Polynomial

theorem onCube_eq {n : ℕ} (F : Profile n) :
    SymBoolDeficit.onCube F = SymBoolFunc.onCube (K := ℝ) F := rfl

theorem degree_eq {n : ℕ} (F : Profile n) : SymBoolDeficit.degree F = SymBoolFunc.degree F := rfl

theorem exactRealDegree_eq {n : ℕ} (u : Cube n → ℝ) :
    SymBoolDeficit.exactRealDegree u = SymBoolFunc.exactRealDegree u := by
  classical
  obtain ⟨p, hp, hpd⟩ := SymBoolFunc.exactRealDegree_attained u
  set a := SymBoolFunc.multilinearCoefficients p
  have ha : ∀ S, MvPolynomial.eval (SymBoolFunc.cubePoint S) (SymBoolFunc.cubePolynomial a) = u S :=
    fun S ↦ by rw [SymBoolFunc.eval_cubePolynomial, SymBoolFunc.cubeEval_multilinearCoefficients, hp]
  have hmul : ∀ i, (SymBoolFunc.cubePolynomial a).degreeOf i ≤ 1 := by
    intro i
    rw [MvPolynomial.degreeOf_le_iff]
    intro m hm
    have hm' := MvPolynomial.support_sum hm
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at hm'
    obtain ⟨S, hS⟩ := hm'
    have := MvPolynomial.support_monomial_subset hS
    rw [Finset.mem_singleton] at this
    subst this
    rw [SymBoolFunc.cubeExponent_apply]
    split_ifs <;> omega
  have hmem : (SymBoolFunc.cubePolynomial a).totalDegree ∈ {d : ℕ | ∃ p : MvPolynomial (Fin n) ℝ,
      (∀ i, p.degreeOf i ≤ 1) ∧ (∀ x : Cube n, MvPolynomial.eval (cubePoint x) p = u x) ∧
        p.totalDegree = d} := ⟨_, hmul, ha, rfl⟩
  apply le_antisymm
  · refine (Nat.sInf_le hmem).trans ?_
    rw [SymBoolFunc.totalDegree_cubePolynomial, ← hpd]
    exact SymBoolFunc.cubeDegree_multilinearCoefficients_le p
  · apply le_csInf ⟨_, hmem⟩
    rintro d ⟨q, -, hq, rfl⟩
    exact SymBoolFunc.exactRealDegree_le u q hq

theorem lemma_3_1__sol :
    (∀ (n : ℕ) (F : Profile n), exactRealDegree (onCube F) = degree F) ∧
    (∀ (N : ℕ) (G : Fin (N + 1) → ℝ) (r : ℕ), r ≤ N + 1 →
      ((∀ j : ℕ, j < r →
          ∑ x : Fin (N + 1), (-1 : ℝ) ^ (x : ℕ) * (N.choose x : ℝ) * (x : ℝ) ^ j * G x = 0) ↔
        (gridInterpolant G).degree < ((N + 1 - r : ℕ) : WithBot ℕ))) := by
  refine ⟨fun n F ↦ ?_, fun N G r hr ↦ ?_⟩
  · rw [exactRealDegree_eq, onCube_eq, degree_eq, SymBoolFunc.exactRealDegree_onCube]
  · exact SymBoolFunc.moments_vanish_iff_degree_lt hr G

end SymBoolDeficit.Bridge

end

theorem solution : type_of% @SymBoolDeficit.Bridge.lemma_3_1__sol := @SymBoolDeficit.Bridge.lemma_3_1__sol
