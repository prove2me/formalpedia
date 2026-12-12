-- Prove2me | solution 1 for SymBoolFunc.bilateral_gf
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T20:49:06.435178+00:00
-- url     : https://prove2.me/submissions/5be6698e-b801-4589-acb1-fa41ce887ae7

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
import Definitions.hex_4f.hex_ec.Def_SymBoolFunc_Prediction
import Definitions.hex_65.hex_ad.Def_SymBoolFunc_RationalFilter
import Definitions.hex_e5.hex_8c.Def_SymBoolFunc_Separation
import Definitions.hex_8e.hex_e9.Def_SymBoolFunc_Heights
import Definitions.hex_f3.hex_33.Def_SymBoolFunc_CircleWeights
import Definitions.hex_0b.hex_01.Def_SymBoolFunc_ContourIdentity
import Definitions.hex_d4.hex_6e.Def_SymBoolFunc_AveragedRays

section

namespace SymBoolFunc

open Polynomial

variable {K : Type*} [Field K]

theorem sequenceShift_pow_apply (n : ℕ) (y : ℤ → K) (k : ℤ) :
    (sequenceShift ^ n) y k = y (k + n) := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply]
    change (sequenceShift ^ n) y (k + 1) = _
    rw [ih]
    congr 1
    push_cast
    ring

/-- Evaluating a polynomial at the shift gives the coefficient sum used in recurrences. -/
theorem aeval_sequenceShift_apply (P : K[X]) (y : ℤ → K) (k : ℤ) :
    (aeval sequenceShift P) y k = P.sum (fun j a ↦ y (k + j) * a) := by
  have hd : P.degree < (P.natDegree + 1 : ℕ) :=
    degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_self P.natDegree)
  rw [aeval_eq_sum_range' (Nat.lt_succ_self P.natDegree),
    ← Polynomial.sum_fin (fun j a ↦ y (k + j) * a) (fun _ ↦ mul_zero _) hd,
    ← Fin.sum_univ_eq_sum_range]
  simp only [LinearMap.sum_apply, Finset.sum_apply, LinearMap.smul_apply, Pi.smul_apply,
    smul_eq_mul, sequenceShift_pow_apply, mul_comm]

theorem twoSidedPolynomialRecurrence_iff_aeval {P : K[X]} {y : ℤ → K} :
    TwoSidedPolynomialRecurrence y P ↔ (aeval sequenceShift P) y = 0 := by
  simp only [TwoSidedPolynomialRecurrence, funext_iff, aeval_sequenceShift_apply, Pi.zero_apply]

end SymBoolFunc

end

section

namespace SymBoolFunc

open Metric Finset

noncomputable def analyticTaylorCoeff (f : ℂ → ℂ) (j : ℕ) : ℂ :=
  iteratedDeriv j f 0 / (j.factorial : ℂ)

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Matrix Finset

variable {K : Type*} [Field K]

/-- Taylor coefficients are the usual derivatives divided by the factorial. -/
theorem taylor_coeff_eq_derivative_div {K : Type*} [Field K] [CharZero K]
    (a : K) (m : ℕ) (P : K[X]) :
    (taylor a P).coeff m = ((derivative^[m]) P).eval a / (m.factorial : K) := by
  have h := congrArg (fun Q : K[X] ↦ Q.eval a)
    (congrFun (factorial_smul_hasseDeriv (R := K) (k := m)) P)
  change (m.factorial • hasseDeriv m P).eval a = ((derivative^[m]) P).eval a at h
  rw [eval_smul, nsmul_eq_mul] at h
  rw [taylor_coeff]
  apply (eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))).mpr
  simpa only [mul_comm] using h

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Metric

theorem polynomial_iteratedDeriv_eval (P : ℂ[X]) (j : ℕ) :
    iteratedDeriv j (fun z ↦ P.eval z) = fun z ↦ ((derivative^[j]) P).eval z := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [iteratedDeriv_succ, ih, Function.iterate_succ_apply']
    funext z
    exact Polynomial.deriv _

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Finset Filter
open scoped Topology

theorem analyticTaylorCoeff_polynomial (P : ℂ[X]) (j : ℕ) :
    analyticTaylorCoeff (fun z ↦ P.eval z) j = P.coeff j := by
  rw [analyticTaylorCoeff, polynomial_iteratedDeriv_eval,
    ← taylor_coeff_eq_derivative_div]
  simp

theorem analyticTaylorCoeff_congr {f g : ℂ → ℂ} (hfg : f =ᶠ[𝓝 0] g) (j : ℕ) :
    analyticTaylorCoeff f j = analyticTaylorCoeff g j := by
  rw [analyticTaylorCoeff, analyticTaylorCoeff, hfg.iteratedDeriv_eq]

theorem analyticTaylorCoeff_mul {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hg : AnalyticAt ℂ g 0) (j : ℕ) :
    analyticTaylorCoeff (fun z ↦ f z * g z) j =
      ∑ i ∈ range (j + 1), analyticTaylorCoeff f i * analyticTaylorCoeff g (j - i) := by
  rw [analyticTaylorCoeff, iteratedDeriv_fun_mul hf.contDiffAt hg.contDiffAt, sum_div]
  apply sum_congr rfl
  intro i hi
  have hij : i ≤ j := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [Nat.cast_choose ℂ hij, analyticTaylorCoeff, analyticTaylorCoeff]
  have hfac (k : ℕ) : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp [hfac]

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Finset
open scoped ComplexConjugate

theorem rationalCoeff_convolution (N D : ℂ[X]) (hD : D.coeff 0 ≠ 0) (m : ℕ) :
    ∑ i ∈ range (m + 1), D.coeff i * rationalCoeff N D (m - i) = N.coeff m := by
  have hD' : PowerSeries.constantCoeff (D : PowerSeries ℂ) ≠ 0 := by
    rwa [Polynomial.constantCoeff_coe]
  have h : (D : PowerSeries ℂ) * ((N : PowerSeries ℂ) * (D : PowerSeries ℂ)⁻¹) = N := by
    rw [mul_left_comm, PowerSeries.mul_inv_cancel _ hD', mul_one]
  have := congrArg (PowerSeries.coeff m) h
  rw [PowerSeries.coeff_mul, Polynomial.coeff_coe, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    at this
  simpa [rationalCoeff, Polynomial.coeff_coe] using this

/-- Two sequences with the same convolution against `D`, `D(0) ≠ 0`, are equal. -/
theorem eq_of_convolution_eq (D : ℂ[X]) (hD : D.coeff 0 ≠ 0) (a b : ℕ → ℂ)
    (h : ∀ m, ∑ i ∈ range (m + 1), D.coeff i * a (m - i) =
      ∑ i ∈ range (m + 1), D.coeff i * b (m - i)) : a = b := by
  funext m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    have hm := h m
    rw [sum_range_succ', sum_range_succ'] at hm
    have hrest : ∑ i ∈ range m, D.coeff (i + 1) * a (m - (i + 1)) =
        ∑ i ∈ range m, D.coeff (i + 1) * b (m - (i + 1)) := by
      apply sum_congr rfl; intro i hi
      rw [ih (m - (i + 1)) (by have := mem_range.mp hi; omega)]
    rw [hrest, Nat.sub_zero] at hm
    have := add_left_cancel hm
    exact mul_left_cancel₀ hD this

theorem rationalCoeff_eq_analyticTaylorCoeff (N D : ℂ[X]) (hD : D.coeff 0 ≠ 0) (j : ℕ) :
    rationalCoeff N D j = analyticTaylorCoeff (fun z ↦ N.eval z / D.eval z) j := by
  have hD0 : D.eval 0 ≠ 0 := by rwa [← coeff_zero_eq_eval_zero]
  have hfan : AnalyticAt ℂ (fun z ↦ N.eval z / D.eval z) 0 :=
    (N.differentiable.analyticAt 0).div (D.differentiable.analyticAt 0) hD0
  have hconv : ∀ m, ∑ i ∈ range (m + 1), D.coeff i *
      analyticTaylorCoeff (fun z ↦ N.eval z / D.eval z) (m - i) = N.coeff m := by
    intro m
    have hev : (fun z ↦ D.eval z * (N.eval z / D.eval z)) =ᶠ[nhds 0] fun z ↦ N.eval z := by
      have hc : ContinuousAt (fun z ↦ D.eval z) 0 := D.continuous.continuousAt
      filter_upwards [hc.eventually_ne hD0] with z hz
      field_simp
    have := analyticTaylorCoeff_mul (D.differentiable.analyticAt 0) hfan m
    rw [analyticTaylorCoeff_congr hev, analyticTaylorCoeff_polynomial] at this
    rw [this]
    apply sum_congr rfl; intro i _
    rw [analyticTaylorCoeff_polynomial]
  have := eq_of_convolution_eq D hD (rationalCoeff N D)
    (analyticTaylorCoeff (fun z ↦ N.eval z / D.eval z))
    (fun m ↦ by rw [rationalCoeff_convolution N D hD m, hconv m])
  exact congrFun this j

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Finset

theorem aeval_sequenceShift_eq_range (P : ℂ[X]) {K : ℕ} (hP : P.natDegree ≤ K) (y : ℤ → ℂ)
    (k : ℤ) : aeval sequenceShift P y k = ∑ i ∈ range (K + 1), P.coeff i * y (k + i) := by
  rw [aeval_sequenceShift_apply, sum_over_range' P (fun _ ↦ mul_zero _) (K + 1) (by omega)]
  exact sum_congr rfl fun i _ ↦ mul_comm _ _

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Finset
open scoped Real Interval

theorem hasSum_rationalCoeff {N D : ℂ[X]} {R : ℝ} (hD : ∀ z : ℂ, ‖z‖ < R → D.eval z ≠ 0)
    {z : ℂ} (hz : ‖z‖ < R) :
    HasSum (fun j ↦ rationalCoeff N D j * z ^ j) (N.eval z / D.eval z) := by
  have hR : 0 < R := (norm_nonneg z).trans_lt hz
  have hD0 : D.coeff 0 ≠ 0 := by
    rw [coeff_zero_eq_eval_zero]; exact hD 0 (by simpa using hR)
  have hd : DifferentiableOn ℂ (fun w ↦ N.eval w / D.eval w) (Metric.ball 0 R) := fun w hw ↦
    ((N.differentiable w).div (D.differentiable w)
      (hD w (mem_ball_zero_iff.mp hw))).differentiableWithinAt
  have := Complex.hasSum_taylorSeries_on_ball hd (mem_ball_zero_iff.mpr hz)
  convert this using 1 <;> try with_reducible_and_instances rfl
  funext j
  rw [rationalCoeff_eq_analyticTaylorCoeff N D hD0]
  simp only [analyticTaylorCoeff, sub_zero, smul_eq_mul]
  ring

theorem eval_reverse_eq (P : ℂ[X]) {z : ℂ} (hz : z ≠ 0) :
    P.reverse.eval z = z ^ P.natDegree * P.eval z⁻¹ := by
  let _ := invertibleOfNonzero (inv_ne_zero hz)
  have h := eval₂_reverse_mul_pow (RingHom.id ℂ) z⁻¹ P
  rw [invOf_eq_inv, inv_inv] at h
  change P.reverse.eval z * z⁻¹ ^ P.natDegree = P.eval z⁻¹ at h
  rw [← h, mul_left_comm, ← mul_pow, mul_inv_cancel₀ hz, one_pow, mul_one]

theorem coeff_reverse_of_le (P : ℂ[X]) {i : ℕ} (hi : i ≤ P.natDegree) :
    P.reverse.coeff i = P.coeff (P.natDegree - i) := by
  rw [coeff_reverse, revAt_le hi]

theorem coeff_reverse_of_gt (P : ℂ[X]) {i : ℕ} (hi : P.natDegree < i) : P.reverse.coeff i = 0 := by
  rw [coeff_reverse, revAt_eq_self_of_lt hi]
  exact coeff_eq_zero_of_natDegree_lt hi

/-- The recurrence at index `k₀` as a finite sum over `range (d+1)`. -/
theorem recurrence_sum {v : ℤ → ℂ} {P : ℂ[X]} (hv : TwoSidedPolynomialRecurrence v P) (k₀ : ℤ) :
    ∑ i ∈ range (P.natDegree + 1), P.coeff i * v (k₀ + i) = 0 := by
  have h := congrFun ((twoSidedPolynomialRecurrence_iff_aeval).mp hv) k₀
  rwa [aeval_sequenceShift_eq_range P le_rfl, Pi.zero_apply] at h

theorem conv_inner_eq_zero {v : ℤ → ℂ} {P : ℂ[X]} (hv : TwoSidedPolynomialRecurrence v P)
    (m : ℤ) {k : ℕ} (hk : P.natDegree ≤ k) :
    ∑ i ∈ range (k + 1), P.reverse.coeff i * v (m + (k - i : ℕ)) = 0 := by
  set d := P.natDegree
  have h1 : ∑ i ∈ range (k + 1), P.reverse.coeff i * v (m + (k - i : ℕ)) =
      ∑ i ∈ range (d + 1), P.coeff (d - i) * v (m + (k - i : ℕ)) := by
    symm
    rw [← sum_range_add_sum_Ico _ (by omega : d + 1 ≤ k + 1)]
    have h2 : ∑ i ∈ Ico (d + 1) (k + 1), P.reverse.coeff i * v (m + (k - i : ℕ)) = 0 :=
      sum_eq_zero fun i hi ↦ by
        rw [coeff_reverse_of_gt P (by have := (mem_Ico.mp hi).1; omega), zero_mul]
    rw [h2, add_zero]
    exact sum_congr rfl fun i hi ↦ by
      rw [coeff_reverse_of_le P (by have := mem_range.mp hi; omega)]
  rw [h1, ← sum_range_reflect]
  have h3 := recurrence_sum hv (m + (k - d : ℕ))
  rw [← h3]
  refine sum_congr rfl fun i hi ↦ ?_
  have hi' := mem_range.mp hi
  rw [show d - (d + 1 - 1 - i) = i by omega]
  congr 2
  omega

theorem conv_outer_eq_zero {v : ℤ → ℂ} {P : ℂ[X]} (hv : TwoSidedPolynomialRecurrence v P)
    (m : ℤ) {k : ℕ} (hk : P.natDegree ≤ k) :
    ∑ i ∈ range (k + 1), P.coeff i * v (m - ((k - i + 1 : ℕ) : ℤ)) = 0 := by
  set d := P.natDegree
  rw [← sum_range_add_sum_Ico _ (by omega : d + 1 ≤ k + 1)]
  have h2 : ∑ i ∈ Ico (d + 1) (k + 1), P.coeff i * v (m - ((k - i + 1 : ℕ) : ℤ)) = 0 :=
    sum_eq_zero fun i hi ↦ by
      rw [coeff_eq_zero_of_natDegree_lt (by have := (mem_Ico.mp hi).1; omega), zero_mul]
  rw [h2, add_zero, ← recurrence_sum hv (m - 1 - k)]
  refine sum_congr rfl fun i hi ↦ ?_
  have hi' := mem_range.mp hi
  congr 2
  omega

/-- The key identity between the inner and outer numerators. -/
theorem conv_inner_add_outer {v : ℤ → ℂ} {P : ℂ[X]} (hv : TwoSidedPolynomialRecurrence v P)
    (m : ℤ) {l : ℕ} (hl : l < P.natDegree) :
    ∑ i ∈ range (P.natDegree - 1 - l + 1),
        P.reverse.coeff i * v (m + (P.natDegree - 1 - l - i : ℕ)) +
      ∑ i ∈ range (l + 1), P.coeff i * v (m - ((l - i + 1 : ℕ) : ℤ)) = 0 := by
  set d := P.natDegree with hd
  have hfull := recurrence_sum hv (m - 1 - l)
  rw [← sum_range_add_sum_Ico _ (by omega : l + 1 ≤ d + 1)] at hfull
  rw [← hfull, add_comm]
  congr 1
  · refine sum_congr rfl fun i hi ↦ ?_
    have hi' := mem_range.mp hi
    congr 2
    omega
  · rw [sum_Ico_eq_sum_range, show d + 1 - (l + 1) = d - 1 - l + 1 by omega,
      ← sum_range_reflect]
    refine sum_congr rfl fun i hi ↦ ?_
    have hi' := mem_range.mp hi
    rw [coeff_reverse_of_le P (by omega),
      show P.natDegree - (d - 1 - l + 1 - 1 - i) = l + 1 + i by omega]
    congr 2
    push_cast
    omega

/-- The rational generating function of a two-sided recurrence: with `D = P.reverse`, the
series `∑_{j≥0} v_{m+j} z^j` and `-∑_{j≥1} v_{m-j} z^{-j}` are both expansions of one
rational function `N/D`, inside and outside the annulus of the reciprocal roots. -/
theorem bilateral_gf__sol {v : ℤ → ℂ} {P : ℂ[X]} (hPm : P.Monic) (hP0 : P.coeff 0 ≠ 0)
    (hv : TwoSidedPolynomialRecurrence v P) {r₁ r₂ : ℝ} (hr₂ : 0 < r₂)
    (hroots : ∀ a ∈ P.roots, r₁ ≤ ‖a‖ ∧ ‖a‖ ≤ r₂) (m : ℤ) :
    ∃ N : ℂ[X],
      (∀ z : ℂ, ‖z‖ * r₂ < 1 →
        HasSum (fun j : ℕ ↦ v (m + j) * z ^ j) (N.eval z / P.reverse.eval z)) ∧
      (∀ z : ℂ, 1 < ‖z‖ * r₁ →
        HasSum (fun j : ℕ ↦ v (m - ((j + 1 : ℕ) : ℤ)) * z⁻¹ ^ (j + 1))
          (-(N.eval z / P.reverse.eval z))) := by
  set d := P.natDegree with hd
  set D := P.reverse with hD
  have hD0 : D.coeff 0 ≠ 0 := by
    rw [hD, coeff_zero_reverse, hPm.leadingCoeff]; exact one_ne_zero
  have hDne : ∀ z : ℂ, ‖z‖ < r₂⁻¹ → D.eval z ≠ 0 := by
    intro z hz
    by_cases hz0 : z = 0
    · rw [hz0, ← coeff_zero_eq_eval_zero]; exact hD0
    rw [hD, eval_reverse_eq P hz0]
    refine mul_ne_zero (pow_ne_zero _ hz0) fun h ↦ ?_
    have hmem : z⁻¹ ∈ P.roots := (mem_roots hPm.ne_zero).mpr h
    have h2 := (hroots _ hmem).2
    rw [norm_inv] at h2
    have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have h3 : r₂⁻¹ ≤ ‖z‖ := by
      rw [inv_le_comm₀ hr₂ hzpos]; exact h2
    linarith
  have hPne : ∀ w : ℂ, ‖w‖ < r₁ → P.eval w ≠ 0 := by
    intro w hw h
    have hmem : w ∈ P.roots := (mem_roots hPm.ne_zero).mpr h
    linarith [(hroots _ hmem).1]
  -- the inner numerator
  set c : ℕ → ℂ := fun j ↦ v (m + j) with hc
  set cv : ℕ → ℂ := fun k ↦ ∑ i ∈ range (k + 1), D.coeff i * c (k - i) with hcv
  set N : ℂ[X] := ∑ k ∈ range d, C (cv k) * X ^ k with hN
  have hNcoeff : ∀ k, N.coeff k = if k < d then cv k else 0 := by
    intro k; rw [hN, finsetSum_coeff]; simp only [coeff_C_mul_X_pow]
    rw [sum_ite_eq]; simp [mem_range]
  have hcN : ∀ j, c j = rationalCoeff N D j := by
    have := eq_of_convolution_eq D hD0 c (rationalCoeff N D) (fun k ↦ by
      rw [rationalCoeff_convolution N D hD0 k, hNcoeff]
      split_ifs with hk
      · rfl
      · exact conv_inner_eq_zero hv m (by omega))
    exact fun j ↦ congrFun this j
  -- the outer numerator `N₂ = -(reflect (d-1) N)`
  set u : ℕ → ℂ := fun j ↦ v (m - ((j + 1 : ℕ) : ℤ)) with hu
  set N₂ : ℂ[X] := -reflect (d - 1) N with hN₂
  have hN₂coeff : ∀ l, N₂.coeff l =
      if l < d then ∑ i ∈ range (l + 1), P.coeff i * u (l - i) else 0 := by
    intro l
    rw [hN₂, coeff_neg, coeff_reflect, hNcoeff]
    split_ifs with h1 h2 h2
    · have key := conv_inner_add_outer hv m h2
      rw [← hd, ← hD] at key
      rw [revAt_le (by omega)]
      simp only [hcv, hc, hu]
      linear_combination -key
    · exfalso
      rcases le_or_gt l (d - 1) with h | h
      · rw [revAt_le h] at h1; omega
      · rw [revAt_eq_self_of_lt h] at h1; omega
    · exfalso
      rw [revAt_le (by omega)] at h1
      omega
    · exact neg_zero
  have huN : ∀ j, u j = rationalCoeff N₂ P j := by
    have := eq_of_convolution_eq P hP0 u (rationalCoeff N₂ P) (fun k ↦ by
      rw [rationalCoeff_convolution N₂ P hP0 k, hN₂coeff]
      split_ifs with hk
      · rfl
      · exact conv_outer_eq_zero hv m (by omega))
    exact fun j ↦ congrFun this j
  have hNdeg : N.natDegree ≤ d - 1 := natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
    rw [hNcoeff]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
  refine ⟨N, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · have hz' : ‖z‖ < r₂⁻¹ := by rw [← one_div]; exact (lt_div_iff₀ hr₂).mpr hz
    have h := hasSum_rationalCoeff (N := N) hDne hz'
    convert h using 1
    funext j
    rw [← hcN j]
  · have hz0 : z ≠ 0 := by
      rintro rfl; rw [norm_zero, zero_mul] at hz; linarith
    have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hw : ‖z⁻¹‖ < r₁ := by
      rw [norm_inv, ← one_div, div_lt_iff₀ hzpos]; linarith [mul_comm ‖z‖ r₁]
    have h := (hasSum_rationalCoeff (N := N₂) (D := P) hPne hw).mul_left z⁻¹
    convert h using 1 <;> try with_reducible_and_instances rfl
    · funext j
      rw [← huN j]
      simp only [hu]
      ring
    · rcases Nat.eq_zero_or_pos d with hd0 | hd0
      · have hN0 : N = 0 := by rw [hN, hd0, range_zero, sum_empty]
        simp [hN₂, hN0]
      · have hrefl : (reflect (d - 1) N).eval z⁻¹ * z ^ (d - 1) = N.eval z := by
          let _ := invertibleOfNonzero hz0
          have := eval₂_reflect_mul_pow (RingHom.id ℂ) z (d - 1) N hNdeg
          rw [invOf_eq_inv] at this
          exact this
        have hPz : P.eval z⁻¹ ≠ 0 := hPne _ hw
        rw [hD, eval_reverse_eq P hz0, hN₂, eval_neg, ← hrefl]
        have hzd : z ^ P.natDegree = z ^ (d - 1) * z := by
          rw [← pow_succ, Nat.sub_add_cancel hd0]
        rw [hzd]
        field_simp

open scoped ComplexConjugate

end SymBoolFunc

end

theorem solution : type_of% @SymBoolFunc.bilateral_gf__sol := @SymBoolFunc.bilateral_gf__sol
