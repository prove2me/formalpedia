-- Prove2me | solution 1 for SymBoolFunc.model_space_scale_bound
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T20:50:54.308817+00:00
-- url     : https://prove2.me/submissions/0c140cb0-e3be-4b03-9869-5878b4dee9cd

import Mathlib
import Definitions.hex_47.hex_94.Def_SymBoolFunc_Basic
import Definitions.hex_38.hex_e7.Def_SymBoolFunc_Moments
import Definitions.hex_3f.hex_7c.Def_SymBoolFunc_HankelRank
import Definitions.hex_f8.hex_27.Def_SymBoolFunc_FiniteRecurrence
import Definitions.hex_cf.hex_7a.Def_SymBoolFunc_TwoSidedRecurrence
import Definitions.hex_62.hex_9b.Def_SymBoolFunc_CircleCoefficients
import Definitions.hex_b9.hex_ef.Def_SymBoolFunc_AnalyticCircleSeries
import Definitions.hex_62.hex_2a.Def_SymBoolFunc_Companion
import Definitions.hex_24.hex_f3.Def_SymBoolFunc_CoefficientNorm
import Definitions.hex_20.hex_b5.Def_SymBoolFunc_RationalCoeff
import Definitions.hex_2f.hex_0a.Def_SymBoolFunc_CoefficientHilbertSpace
import Definitions.hex_d8.hex_a9.Def_SymBoolFunc_ModelSpace
import Theorems.hex_0f.hex_78.Thm_SymBoolFunc_norm_blaschke_le_four

section

namespace SymBoolFunc

open MeasureTheory Polynomial
open scoped ComplexConjugate

theorem unitCircleParam_pow (k : ℕ) (t : AddCircle (1 : ℝ)) :
    unitCircleParam t ^ k = fourier (k : ℤ) t := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, Nat.cast_add, Nat.cast_one, fourier_add]
    rfl

end SymBoolFunc

end

section

namespace SymBoolFunc

open Metric Finset

noncomputable def analyticTaylorCoeff (f : ℂ → ℂ) (j : ℕ) : ℂ :=
  iteratedDeriv j f 0 / (j.factorial : ℂ)

theorem norm_analyticTaylorCoeff_le_radius {f : ℂ → ℂ} {r A : ℝ} (hr : 0 < r)
    (hf : DiffContOnCl ℂ f (ball 0 r)) (hbound : ∀ z ∈ sphere 0 r, ‖f z‖ ≤ A)
    (j : ℕ) : ‖analyticTaylorCoeff f j‖ ≤ A / r ^ j := by
  have he := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hr hf hbound
  rw [analyticTaylorCoeff, norm_div, Complex.norm_natCast]
  apply (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos j))).mpr
  convert he using 1
  all_goals first | rfl | ring

end SymBoolFunc

end

section

namespace SymBoolFunc

open Metric MeasureTheory

theorem exists_larger_analytic_disk {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (closedBall 0 1)) :
    ∃ r : ℝ, 1 < r ∧ AnalyticOnNhd ℂ f (closedBall 0 r) := by
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_cthickening_subset_open
    (isOpen_analyticAt ℂ f) hf
  rw [cthickening_closedBall hδ.le zero_le_one] at hsub
  exact ⟨δ + 1, by linarith, hsub⟩

theorem summable_norm_analyticTaylorCoeff {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (closedBall 0 1)) :
    Summable (fun n ↦ ‖analyticTaylorCoeff f n‖) := by
  obtain ⟨r, hr, hfr⟩ := exists_larger_analytic_disk hf
  obtain ⟨A, hA⟩ := (isCompact_sphere (0 : ℂ) r).exists_bound_of_continuousOn
    (hfr.continuousOn.mono sphere_subset_closedBall)
  have hs : Summable (fun n : ℕ ↦ A * (r⁻¹) ^ n) :=
    (summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hr)).mul_left A
  apply hs.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
  simpa only [div_eq_mul_inv, inv_pow] using norm_analyticTaylorCoeff_le_radius
    (zero_lt_one.trans hr)
    ((hfr.differentiableOn.mono closure_ball_subset_closedBall).diffContOnCl) hA n

theorem hasSum_analytic_circle_series {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (closedBall 0 1)) :
    HasSum (fun n : ℕ ↦ analyticTaylorCoeff f n • (fourier (n : ℤ) :
      C(AddCircle (1 : ℝ), ℂ))) (analyticCircleMap f hf) := by
  have hs : Summable (fun n : ℕ ↦ analyticTaylorCoeff f n • (fourier (n : ℤ) :
      C(AddCircle (1 : ℝ), ℂ))) := by
    apply Summable.of_norm
    simpa only [norm_smul, fourier_norm, mul_one] using summable_norm_analyticTaylorCoeff hf
  have he : (∑' n : ℕ, analyticTaylorCoeff f n • (fourier (n : ℤ) :
      C(AddCircle (1 : ℝ), ℂ))) = analyticCircleMap f hf := by
    ext t
    apply ((ContinuousMap.evalCLM ℂ t).hasSum hs.hasSum).unique
    obtain ⟨r, hr, hfr⟩ := exists_larger_analytic_disk hf
    have ht : unitCircleParam t ∈ ball (0 : ℂ) r := by
      simpa only [mem_ball, dist_zero_right, norm_unitCircleParam] using hr
    convert Complex.hasSum_taylorSeries_on_ball
      (hfr.differentiableOn.mono ball_subset_closedBall) ht using 1 <;> try with_reducible_and_instances rfl
    · ext n
      simp only [ContinuousMap.evalCLM_apply, ContinuousMap.smul_apply,
        ← unitCircleParam_pow, analyticTaylorCoeff, sub_zero, smul_eq_mul]
      ring
    · rfl
  exact he ▸ hs.hasSum

noncomputable def circleFourierCoeffCLM (k : ℤ) : C(AddCircle (1 : ℝ), ℂ) →L[ℂ] ℂ :=
  (lp.evalCLM ℂ (fun _ : ℤ ↦ ℂ) 2 k).comp
    (fourierBasis.repr.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ))

theorem circleFourierCoeffCLM_apply (k : ℤ) (f : C(AddCircle (1 : ℝ), ℂ)) :
    circleFourierCoeffCLM k f = fourierCoeff f k := by
  change fourierBasis.repr (ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ f) k = _
  rw [fourierBasis_repr, fourierCoeff_toLp]

theorem fourierCoeff_analyticCircleMap_nat {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (closedBall 0 1)) (k : ℕ) :
    fourierCoeff (analyticCircleMap f hf) (k : ℤ) = analyticTaylorCoeff f k := by
  have hs := (circleFourierCoeffCLM k).hasSum (hasSum_analytic_circle_series hf)
  simp only [map_smul, circleFourierCoeffCLM_apply,
    fourierCoeff_fourier] at hs
  have he : (fun n : ℕ ↦ analyticTaylorCoeff f n •
      (Pi.single (n : ℤ) (1 : ℂ) : ℤ → ℂ) (k : ℤ)) =
      (Pi.single k (analyticTaylorCoeff f k) : ℕ → ℂ) := by
    funext n
    by_cases hn : n = k
    · subst n
      simp
    · simp [hn, Ne.symm hn]
  rw [he] at hs
  apply hs.unique
  simpa only [Pi.single_eq_same] using
    (hasSum_single (f := (Pi.single k (analyticTaylorCoeff f k) : ℕ → ℂ)) k
      (fun n hn ↦ by simp [hn]))

theorem fourierCoeff_analyticCircleMap_neg {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (closedBall 0 1)) {k : ℤ} (hk : k < 0) :
    fourierCoeff (analyticCircleMap f hf) k = 0 := by
  have hs := (circleFourierCoeffCLM k).hasSum (hasSum_analytic_circle_series hf)
  simp only [map_smul, circleFourierCoeffCLM_apply,
    fourierCoeff_fourier] at hs
  have he : (fun n : ℕ ↦ analyticTaylorCoeff f n •
      (Pi.single (n : ℤ) (1 : ℂ) : ℤ → ℂ) k) = 0 := by
    funext n
    have hnk : k ≠ (n : ℤ) := ne_of_lt (hk.trans_le (Int.natCast_nonneg n))
    simp [hnk]
  rw [he] at hs
  exact hs.unique hasSum_zero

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

open Metric MeasureTheory Polynomial Finset
open scoped ComplexConjugate

theorem hasSum_circle_inner (f g : C(AddCircle (1 : ℝ), ℂ)) :
    HasSum (fun k : ℤ ↦ fourierCoeff g k * conj (fourierCoeff f k))
      (∫ t, g t * conj (f t) ∂AddCircle.haarAddCircle) := by
  have hs := lp.hasSum_inner (𝕜 := ℂ)
    (fourierBasis.repr (ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ f))
    (fourierBasis.repr (ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ g))
  simpa only [fourierBasis.repr.inner_map_map, fourierBasis_repr, fourierCoeff_toLp,
    RCLike.inner_apply, ContinuousMap.inner_toLp] using hs

theorem hasSum_analytic_circle_inner {f g : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (closedBall 0 1))
    (hg : AnalyticOnNhd ℂ g (closedBall 0 1)) :
    HasSum (fun k : ℕ ↦ analyticTaylorCoeff g k * conj (analyticTaylorCoeff f k))
      (∫ t, g (unitCircleParam t) * conj (f (unitCircleParam t))
        ∂AddCircle.haarAddCircle) := by
  have hs := hasSum_circle_inner (analyticCircleMap f hf) (analyticCircleMap g hg)
  have hzero (k : ℤ) (hk : k ∉ Set.range (Nat.cast : ℕ → ℤ)) :
      fourierCoeff (analyticCircleMap g hg) k *
        conj (fourierCoeff (analyticCircleMap f hf) k) = 0 := by
    have hk0 : k < 0 := by
      by_contra h
      obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_not_gt h)
      exact hk ⟨n, rfl⟩
    rw [fourierCoeff_analyticCircleMap_neg hg hk0, zero_mul]
  have hn := ((Nat.cast_injective : Function.Injective (Nat.cast : ℕ → ℤ)).hasSum_iff
    hzero).mpr hs
  simp only [Function.comp_def, fourierCoeff_analyticCircleMap_nat] at hn
  simpa only [analyticCircleMap_apply] using hn

theorem hasSum_analytic_circle_inner_re {f g : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (closedBall 0 1))
    (hg : AnalyticOnNhd ℂ g (closedBall 0 1)) :
    HasSum (fun k : ℕ ↦ (analyticTaylorCoeff g k * conj (analyticTaylorCoeff f k)).re)
      (∫ t, (g (unitCircleParam t) * conj (f (unitCircleParam t))).re
        ∂AddCircle.haarAddCircle) := by
  have hc := (analyticCircleMap g hg).continuous.mul
    (Complex.continuous_conj.comp (analyticCircleMap f hf).continuous)
  have hi : Integrable (fun t ↦ g (unitCircleParam t) * conj (f (unitCircleParam t)))
      AddCircle.haarAddCircle :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hs := Complex.hasSum_re (hasSum_analytic_circle_inner hf hg)
  convert hs using 1
  exact (show (∫ t, (g (unitCircleParam t) * conj (f (unitCircleParam t))).re
    ∂AddCircle.haarAddCircle) =
      (∫ t, g (unitCircleParam t) * conj (f (unitCircleParam t))
        ∂AddCircle.haarAddCircle).re from integral_re hi)

theorem hasSum_sq_analyticTaylorCoeff {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (closedBall 0 1)) :
    HasSum (fun k : ℕ ↦ ‖analyticTaylorCoeff f k‖ ^ 2)
      (∫ t, ‖f (unitCircleParam t)‖ ^ 2 ∂AddCircle.haarAddCircle) := by
  simpa only [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re] using
    hasSum_analytic_circle_inner_re hf hf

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

open Polynomial Finset Metric MeasureTheory
open scoped ComplexConjugate

theorem analyticOnNhd_quot {N D : ℂ[X]} {s : Set ℂ} (hD : ∀ z ∈ s, D.eval z ≠ 0) :
    AnalyticOnNhd ℂ (fun z ↦ N.eval z / D.eval z) s := fun z hz ↦
  (N.differentiable.analyticAt z).div (D.differentiable.analyticAt z) (hD z hz)

theorem hasSum_sq_rationalCoeff {N D : ℂ[X]} (hD : ∀ z ∈ closedBall (0 : ℂ) 1, D.eval z ≠ 0) :
    HasSum (fun j ↦ ‖rationalCoeff N D j‖ ^ 2)
      (circleNormSq (fun z ↦ N.eval z / D.eval z)) := by
  have hD0 : D.coeff 0 ≠ 0 := by rw [coeff_zero_eq_eval_zero]; exact hD 0 (by simp)
  simpa only [circleNormSq, rationalCoeff_eq_analyticTaylorCoeff N D hD0] using
    hasSum_sq_analyticTaylorCoeff (analyticOnNhd_quot hD)

theorem rationalCoeff_kernel (c : ℂ) (j : ℕ) : rationalCoeff 1 (1 - C c * X) j = c ^ j := by
  have hD : (1 - C c * X).coeff 0 ≠ 0 := by simp
  have h := eq_of_convolution_eq (1 - C c * X) hD (rationalCoeff 1 (1 - C c * X))
    (fun j ↦ c ^ j) (fun m ↦ by
      rw [rationalCoeff_convolution _ _ hD m]
      rcases m with _ | m
      · simp
      · rw [sum_range_succ', sum_range_succ']
        simp only [coeff_sub, coeff_one, coeff_C_mul, coeff_X]
        rw [sum_eq_zero (fun i _ ↦ by simp)]
        simp [pow_succ]; ring)
  exact congrFun h j

theorem kernel_ne_zero {a z : ℂ} (h : ‖a‖ * ‖z‖ < 1) : 1 - conj a * z ≠ 0 := by
  intro h0
  have : conj a * z = 1 := by linear_combination -h0
  have h1 := congrArg norm this
  rw [norm_mul, Complex.norm_conj, norm_one] at h1
  linarith

/-- The reproducing kernel: `∫_𝕋 h \overline{k_a} = h(a)` with `k_a(z) = 1/(1 - ā z)`. -/
theorem integral_mul_conj_kernel {h : ℂ → ℂ} (hh : AnalyticOnNhd ℂ h (closedBall 0 1)) {a : ℂ}
    (ha : ‖a‖ < 1) :
    ∫ t, h (unitCircleParam t) * conj ((1 - conj a * unitCircleParam t)⁻¹)
      ∂AddCircle.haarAddCircle = h a := by
  have hk : ∀ z ∈ closedBall (0 : ℂ) 1, (1 - C (conj a) * X).eval z ≠ 0 := by
    intro z hz
    rw [mem_closedBall, dist_zero_right] at hz
    simp only [eval_sub, eval_one, eval_mul, eval_C, eval_X]
    exact kernel_ne_zero (by nlinarith [norm_nonneg a, norm_nonneg z])
  have hkan := analyticOnNhd_quot (N := 1) hk
  have hs := hasSum_analytic_circle_inner hkan hh
  have hcoeff : ∀ j, analyticTaylorCoeff (fun z ↦ (1 : ℂ[X]).eval z /
      (1 - C (conj a) * X).eval z) j = conj a ^ j := by
    intro j
    rw [← rationalCoeff_eq_analyticTaylorCoeff _ _ (by simp), rationalCoeff_kernel]
  simp only [hcoeff, map_pow, Complex.conj_conj] at hs
  simp only [eval_one, eval_sub, eval_mul, eval_C, eval_X, one_div] at hs
  have ht : HasSum (fun j ↦ analyticTaylorCoeff h j * a ^ j) (h a) := by
    have hd : DifferentiableOn ℂ h (ball 0 1) := fun z hz ↦
      (hh z (ball_subset_closedBall hz)).differentiableAt.differentiableWithinAt
    have := Complex.hasSum_taylorSeries_on_ball hd (mem_ball_zero_iff.mpr ha)
    convert this using 1 <;> try with_reducible_and_instances rfl
    funext j
    simp only [analyticTaylorCoeff, sub_zero, smul_eq_mul]
    ring
  exact hs.unique ht

theorem norm_blaschke_eq_one {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ = 1) :
    ‖(z - a) / (1 - conj a * z)‖ = 1 := by
  have hz1 : z * conj z = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; simp
  have hne : 1 - conj a * z ≠ 0 := kernel_ne_zero (by rw [hz, mul_one]; exact ha)
  have e : 1 - conj a * z = z * conj (z - a) := by rw [map_sub]; linear_combination (-1 : ℂ) * hz1
  have hza : z - a ≠ 0 := by
    intro h0; rw [sub_eq_zero] at h0; rw [h0] at hz; linarith
  rw [norm_div, e, norm_mul, hz, one_mul, Complex.norm_conj]
  exact div_self (norm_ne_zero_iff.mpr hza)

theorem integrable_circle {g : AddCircle (1 : ℝ) → ℂ} (hg : Continuous g) :
    Integrable g AddCircle.haarAddCircle :=
  hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem integrable_circle_real {g : AddCircle (1 : ℝ) → ℝ} (hg : Continuous g) :
    Integrable g AddCircle.haarAddCircle :=
  hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem norm_add_sq_le (u v : ℂ) {τ : ℝ} (hτ : 0 < τ) :
    ‖u + v‖ ^ 2 ≤ (1 + τ) * ‖u‖ ^ 2 + (1 + 1 / τ) * ‖v‖ ^ 2 := by
  have h1 : ‖u + v‖ ≤ ‖u‖ + ‖v‖ := norm_add_le u v
  have h2 : 2 * ‖u‖ * ‖v‖ ≤ τ * ‖u‖ ^ 2 + 1 / τ * ‖v‖ ^ 2 := by
    have := sq_nonneg (τ * ‖u‖ - ‖v‖)
    have e : τ * ‖u‖ ^ 2 + 1 / τ * ‖v‖ ^ 2 - 2 * ‖u‖ * ‖v‖ = (τ * ‖u‖ - ‖v‖) ^ 2 / τ := by
      field_simp; ring
    have : 0 ≤ (τ * ‖u‖ - ‖v‖) ^ 2 / τ := div_nonneg (sq_nonneg _) hτ.le
    linarith
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) h1 2, norm_nonneg u, norm_nonneg v]

theorem modelDen_succ {K : ℕ} (a : Fin (K + 1) → ℂ) :
    modelDen a = (1 - C (conj (a 0)) * X) * modelDen (fun j ↦ a j.succ) := by
  rw [modelDen, Fin.prod_univ_succ]; rfl

theorem natDegree_modelDen_le {K : ℕ} (a : Fin K → ℂ) : (modelDen a).natDegree ≤ K := by
  rw [modelDen]
  refine (natDegree_prod_le _ _).trans ((sum_le_sum fun j _ ↦ ?_).trans
    (show ∑ _j : Fin K, 1 ≤ K by simp))
  refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
  exact (natDegree_C_mul_le _ _).trans (by simp)

theorem eval_modelDen_ne {K : ℕ} {a : Fin K → ℂ} {r q : ℝ} (ha : ∀ j, ‖a j‖ ≤ q)
    (hrq : r * q < 1) {z : ℂ} (hz : ‖z‖ ≤ r) : (modelDen a).eval z ≠ 0 := by
  rw [modelDen, eval_prod]
  apply prod_ne_zero_iff.mpr
  intro j _
  simp only [eval_sub, eval_one, eval_mul, eval_C, eval_X]
  apply kernel_ne_zero
  have hr : 0 ≤ r := (norm_nonneg z).trans hz
  have hq : 0 ≤ q := (norm_nonneg _).trans (ha j)
  calc ‖a j‖ * ‖z‖ ≤ q * r := mul_le_mul (ha j) hz (norm_nonneg _) hq
    _ < 1 := by linarith

theorem one_sub_mul_ne_zero {c z : ℂ} (h : ‖c‖ * ‖z‖ < 1) : 1 - c * z ≠ 0 := by
  have := kernel_ne_zero (a := conj c) (z := z) (by rwa [Complex.norm_conj])
  rwa [Complex.conj_conj] at this

theorem norm_add_sq_eq (u v : ℂ) : ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 + 2 * (u * conj v).re := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- `∫_𝕋 |1/(1 - c z)|² = 1/(1 - |c|²)` for `|c| < 1`. -/
theorem circleNormSq_kernel {c : ℂ} (hc : ‖c‖ < 1) :
    circleNormSq (fun z ↦ (1 - c * z)⁻¹) = 1 / (1 - ‖c‖ ^ 2) := by
  have hD : ∀ z ∈ closedBall (0 : ℂ) 1, (1 - C c * X).eval z ≠ 0 := by
    intro z hz
    rw [mem_closedBall, dist_zero_right] at hz
    simp only [eval_sub, eval_one, eval_mul, eval_C, eval_X]
    exact one_sub_mul_ne_zero (by nlinarith [norm_nonneg c, norm_nonneg z])
  have h1 := hasSum_sq_rationalCoeff (N := 1) hD
  simp only [rationalCoeff_kernel, norm_pow] at h1
  have h2 : HasSum (fun j : ℕ ↦ (‖c‖ ^ j) ^ 2) (1 - ‖c‖ ^ 2)⁻¹ := by
    convert hasSum_geometric_of_lt_one (r := ‖c‖ ^ 2) (by positivity)
      (by nlinarith [norm_nonneg c]) using 1
    funext j; ring
  have e : circleNormSq (fun z ↦ (1 : ℂ[X]).eval z / (1 - C c * X).eval z) =
      circleNormSq (fun z ↦ (1 - c * z)⁻¹) := by
    congr 1; funext z; simp
  rw [← e, h1.unique h2, one_div]

theorem continuous_circle_quot (N D : ℂ[X]) (r : ℂ)
    (hD : ∀ t, D.eval (r * unitCircleParam t) ≠ 0) :
    Continuous (fun t ↦ N.eval (r * unitCircleParam t) / D.eval (r * unitCircleParam t)) :=
  ((N.continuous.comp (continuous_const.mul continuous_unitCircleParam)).div
    (D.continuous.comp (continuous_const.mul continuous_unitCircleParam)) hD)

/-- The scaled kernel: `∫_𝕋 |1/(1 - ā q^{-1/2} z)|² ≤ 2/(1 - |a|²)` for `|a| ≤ q`. -/
theorem circleNormSq_kernel_scaled {q : ℝ} (hq : 1 / 4 ≤ q) (hq1 : q < 1) {a0 : ℂ}
    (ha0 : ‖a0‖ ≤ q) :
    circleNormSq (fun z ↦ (1 - conj a0 * ((Real.sqrt q)⁻¹ * z))⁻¹) ≤ 2 / (1 - ‖a0‖ ^ 2) := by
  set ϱ := (Real.sqrt q)⁻¹ with hϱ
  have hq0 : 0 < q := by linarith
  have hs0 : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq0
  have hss : Real.sqrt q * Real.sqrt q = q := Real.mul_self_sqrt hq0.le
  have hϱ0 : 0 < ϱ := inv_pos.mpr hs0
  have hϱsq : ϱ ^ 2 = 1 / q := by rw [hϱ, inv_pow, sq, hss, one_div]
  have hϱq : ϱ * q < 1 := by
    have : ϱ * q = Real.sqrt q := by
      calc ϱ * q = ϱ * (Real.sqrt q * Real.sqrt q) := by rw [hss]
        _ = Real.sqrt q := by rw [hϱ]; field_simp
    rw [this]; nlinarith
  have e : (fun z ↦ (1 - conj a0 * ((ϱ : ℂ) * z))⁻¹) =
      fun z ↦ (1 - (conj a0 * ϱ) * z)⁻¹ := by funext z; ring_nf
  have hc1 : ‖conj a0 * ϱ‖ < 1 := by
    rw [norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg hϱ0.le]
    have : ‖a0‖ * ϱ ≤ q * ϱ := mul_le_mul_of_nonneg_right ha0 hϱ0.le
    linarith
  rw [e, circleNormSq_kernel hc1]
  have hn : ‖conj a0 * ϱ‖ ^ 2 = ‖a0‖ ^ 2 / q := by
    rw [norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg hϱ0.le, mul_pow,
      hϱsq]; ring
  rw [hn]
  have ha1 : ‖a0‖ ^ 2 < 1 := by nlinarith [norm_nonneg a0]
  have hq2 : ‖a0‖ ^ 2 / q < 1 := by rw [div_lt_one hq0]; nlinarith [norm_nonneg a0]
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  have h1 : ‖a0‖ ^ 2 ≤ q ^ 2 := pow_le_pow_left₀ (norm_nonneg _) ha0 2
  have h4 : ‖a0‖ ^ 2 / q ≤ q := by rw [div_le_iff₀ hq0]; nlinarith
  have hy : ‖a0‖ ^ 2 = q * (‖a0‖ ^ 2 / q) := by field_simp
  have h5 := mul_le_mul_of_nonneg_right h4 (by linarith : (0 : ℝ) ≤ 2 - q)
  nlinarith [sq_nonneg (1 - q)]

/-- The induction behind Lemma `lem:model-space-tail`: with `ϱ = q^{-1/2}`,
`∫_𝕋 |f(ϱ z)|² ≤ (4/15)(16^K - 1) ∫_𝕋 |f|²` for `f = ρ/𝒟₁`, `deg ρ < K`. -/
theorem model_space_scale_bound__sol {q : ℝ} (hq : 1 / 4 ≤ q) (hq1 : q < 1) :
    ∀ (K : ℕ) (a : Fin K → ℂ), (∀ j, ‖a j‖ ≤ q) → ∀ ρ : ℂ[X], ρ.degree < K →
      circleNormSq (fun z ↦ ρ.eval ((Real.sqrt q)⁻¹ * z) /
          (modelDen a).eval ((Real.sqrt q)⁻¹ * z)) ≤
        4 / 15 * (16 ^ K - 1) * circleNormSq (fun z ↦ ρ.eval z / (modelDen a).eval z) := by
  set ϱ := (Real.sqrt q)⁻¹ with hϱ
  have hq0 : 0 < q := by linarith
  have hs0 : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq0
  have hss : Real.sqrt q * Real.sqrt q = q := Real.mul_self_sqrt hq0.le
  have hs1 : Real.sqrt q < 1 := by nlinarith
  have hϱ1 : 1 ≤ ϱ := by rw [hϱ]; exact one_le_inv₀ hs0 |>.mpr hs1.le
  have hϱq : ϱ * q < 1 := by
    have : ϱ * q = Real.sqrt q := by
      calc ϱ * q = ϱ * (Real.sqrt q * Real.sqrt q) := by rw [hss]
        _ = Real.sqrt q := by rw [hϱ]; field_simp
    rw [this]; exact hs1
  have hϱsq : ϱ ^ 2 = 1 / q := by rw [hϱ, inv_pow, sq, hss, one_div]
  have hϱ0 : 0 < ϱ := by linarith
  intro K
  induction K with
  | zero =>
    intro a _ ρ hρ
    have : ρ = 0 := by
      rw [Nat.cast_zero] at hρ
      exact degree_eq_bot.mp (Nat.WithBot.lt_zero_iff.mp hρ)
    subst this
    simp [circleNormSq]
  | succ K ih =>
    intro a ha ρ hρ
    set a0 := a 0 with ha0def
    set a' : Fin K → ℂ := fun j ↦ a j.succ with ha'def
    have ha' : ∀ j, ‖a' j‖ ≤ q := fun j ↦ ha j.succ
    have ha0 : ‖a0‖ ≤ q := ha 0
    set D' := modelDen a' with hD'def
    have hD : modelDen a = (1 - C (conj a0) * X) * D' := modelDen_succ a
    have hD'ne : ∀ z : ℂ, ‖z‖ ≤ ϱ → D'.eval z ≠ 0 := fun z hz ↦ eval_modelDen_ne ha' hϱq hz
    have hkne : ∀ z : ℂ, ‖z‖ ≤ ϱ → 1 - conj a0 * z ≠ 0 := fun z hz ↦ kernel_ne_zero (by
      have : ‖a0‖ * ‖z‖ ≤ q * ϱ := mul_le_mul ha0 hz (norm_nonneg _) hq0.le
      linarith)
    have hDne : ∀ z : ℂ, ‖z‖ ≤ ϱ → (modelDen a).eval z ≠ 0 := fun z hz ↦ by
      rw [hD, eval_mul]
      simp only [eval_sub, eval_one, eval_mul, eval_C, eval_X]
      exact mul_ne_zero (hkne z hz) (hD'ne z hz)
    have ha0ϱ : ‖a0‖ ≤ ϱ := le_trans (by linarith) hϱ1
    set c := ρ.eval a0 / D'.eval a0 with hc
    set p := ρ - C c * D' with hp
    have hproot : p.IsRoot a0 := by
      rw [IsRoot, hp, eval_sub, eval_mul, eval_C, hc, div_mul_cancel₀ _ (hD'ne a0 ha0ϱ),
        sub_self]
    set σ := p /ₘ (X - C a0) with hσ
    have hpσ : (X - C a0) * σ = p := mul_divByMonic_eq_iff_isRoot.mpr hproot
    have hσdeg : σ.degree < (K : ℕ) := by
      by_cases hσ0 : σ = 0
      · rw [hσ0, degree_zero]; exact WithBot.bot_lt_coe _
      have hpdeg : p.natDegree ≤ K := by
        rw [hp]
        refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
        · by_cases hρ0 : ρ = 0
          · rw [hρ0, natDegree_zero]; exact Nat.zero_le _
          · have := (natDegree_lt_iff_degree_lt hρ0).mpr hρ; omega
        · exact (natDegree_C_mul_le _ _).trans (natDegree_modelDen_le a')
      have h1 : p.natDegree = 1 + σ.natDegree := by
        rw [← hpσ, natDegree_mul (X_sub_C_ne_zero a0) hσ0, natDegree_X_sub_C]
      rw [degree_eq_natDegree hσ0]
      exact_mod_cast (show σ.natDegree < K by omega)
    have hIH := ih a' ha' σ hσdeg
    set C' : ℝ := 4 / 15 * (16 ^ K - 1) with hC'
    have hC'0 : 0 ≤ C' := by
      rw [hC']; have : (1 : ℝ) ≤ 16 ^ K := one_le_pow₀ (by norm_num); nlinarith
    -- the functions
    set f : ℂ → ℂ := fun z ↦ ρ.eval z / (modelDen a).eval z with hf
    set g : ℂ → ℂ := fun z ↦ σ.eval z / D'.eval z with hg
    set k : ℂ → ℂ := fun z ↦ (1 - conj a0 * z)⁻¹ with hk
    set B : ℂ → ℂ := fun z ↦ (z - a0) / (1 - conj a0 * z) with hB
    have hdecomp : ∀ z : ℂ, ‖z‖ ≤ ϱ → f z = c * k z + B z * g z := by
      intro z hz
      have h1 := hD'ne z hz
      have h2 := hkne z hz
      have hρz : ρ.eval z = c * D'.eval z + (z - a0) * σ.eval z := by
        have := congrArg (eval z) hpσ
        simp only [eval_mul, eval_sub, eval_X, eval_C, hp] at this
        linear_combination -this
      simp only [hf, hg, hk, hB, hD, eval_mul, eval_sub, eval_one, eval_C, eval_X, hρz]
      field_simp
    have hu : ∀ t, ‖unitCircleParam t‖ ≤ ϱ := fun t ↦ by rw [norm_unitCircleParam]; exact hϱ1
    have huϱ : ∀ t, ‖(ϱ : ℂ) * unitCircleParam t‖ ≤ ϱ := fun t ↦ by
      rw [norm_mul, norm_unitCircleParam, mul_one, Complex.norm_real, Real.norm_of_nonneg hϱ0.le]
    -- continuity on the circle
    have cg : Continuous (fun t ↦ g (unitCircleParam t)) := by
      simpa [one_mul] using continuous_circle_quot σ D' 1 (fun t ↦ hD'ne _ (by simpa using hu t))
    have ck : Continuous (fun t ↦ k (unitCircleParam t)) :=
      (continuous_const.sub (continuous_const.mul continuous_unitCircleParam)).inv₀
        (fun t ↦ hkne _ (hu t))
    have cB : Continuous (fun t ↦ B (unitCircleParam t)) :=
      (continuous_unitCircleParam.sub continuous_const).div
        (continuous_const.sub (continuous_const.mul continuous_unitCircleParam))
        (fun t ↦ hkne _ (hu t))
    -- (1) the norm identity on the unit circle
    have hBan : AnalyticOnNhd ℂ (fun z ↦ B z * g z) (closedBall 0 1) := by
      intro z hz
      rw [mem_closedBall, dist_zero_right] at hz
      have hz' : ‖z‖ ≤ ϱ := hz.trans hϱ1
      exact (((analyticAt_id.sub analyticAt_const).div (analyticAt_const.sub
        (analyticAt_const.mul analyticAt_id)) (hkne z hz')).mul
        ((σ.differentiable.analyticAt z).div (D'.differentiable.analyticAt z) (hD'ne z hz')))
    have hrep := integral_mul_conj_kernel hBan (lt_of_le_of_lt ha0 hq1)
    have hBa0 : B a0 * g a0 = 0 := by simp [hB]
    rw [hBa0] at hrep
    have hpt : ∀ t, ‖f (unitCircleParam t)‖ ^ 2 = ‖c‖ ^ 2 * ‖k (unitCircleParam t)‖ ^ 2 +
        ‖g (unitCircleParam t)‖ ^ 2 + 2 * (c * (k (unitCircleParam t) *
          conj (B (unitCircleParam t) * g (unitCircleParam t)))).re := by
      intro t
      have hB1 : ‖B (unitCircleParam t)‖ = 1 :=
        norm_blaschke_eq_one (lt_of_le_of_lt ha0 hq1) (norm_unitCircleParam t)
      rw [hdecomp _ (hu t), norm_add_sq_eq, norm_mul, norm_mul, hB1, one_mul, mul_pow]
      congr 2; ring_nf
    have hcross : ∫ t, k (unitCircleParam t) * conj (B (unitCircleParam t) *
        g (unitCircleParam t)) ∂AddCircle.haarAddCircle = 0 := by
      have : (fun t ↦ k (unitCircleParam t) * conj (B (unitCircleParam t) *
          g (unitCircleParam t))) = fun t ↦ conj (B (unitCircleParam t) * g (unitCircleParam t) *
            conj (k (unitCircleParam t))) := by
        funext t; simp only [map_mul, Complex.conj_conj]; ring
      rw [this, integral_conj, hrep, map_zero]
    have hnorm : circleNormSq f = ‖c‖ ^ 2 / (1 - ‖a0‖ ^ 2) + circleNormSq g := by
      have hkn : circleNormSq k = 1 / (1 - ‖a0‖ ^ 2) := by
        have := circleNormSq_kernel (c := conj a0) (by rw [Complex.norm_conj]; linarith)
        rwa [Complex.norm_conj] at this
      have i1 : Integrable (fun t ↦ ‖c‖ ^ 2 * ‖k (unitCircleParam t)‖ ^ 2)
          AddCircle.haarAddCircle := integrable_circle_real (continuous_const.mul (ck.norm.pow 2))
      have i2 : Integrable (fun t ↦ ‖g (unitCircleParam t)‖ ^ 2) AddCircle.haarAddCircle :=
        integrable_circle_real (cg.norm.pow 2)
      have i3c : Integrable (fun t ↦ k (unitCircleParam t) *
          conj (B (unitCircleParam t) * g (unitCircleParam t))) AddCircle.haarAddCircle :=
        integrable_circle (ck.mul (Complex.continuous_conj.comp (cB.mul cg)))
      have i3 : Integrable (fun t ↦ 2 * (c * (k (unitCircleParam t) *
          conj (B (unitCircleParam t) * g (unitCircleParam t)))).re) AddCircle.haarAddCircle :=
        (((i3c.const_mul c).re).const_mul 2)
      have h3 : ∫ t, 2 * (c * (k (unitCircleParam t) * conj (B (unitCircleParam t) *
          g (unitCircleParam t)))).re ∂AddCircle.haarAddCircle = 0 := by
        rw [integral_const_mul]
        have := integral_re (i3c.const_mul c)
        simp only [RCLike.re_to_complex] at this
        rw [this, integral_const_mul, hcross, mul_zero, Complex.zero_re, mul_zero]
      have i12 : Integrable (fun t ↦ ‖c‖ ^ 2 * ‖k (unitCircleParam t)‖ ^ 2 +
          ‖g (unitCircleParam t)‖ ^ 2) AddCircle.haarAddCircle := i1.add i2
      rw [circleNormSq, integral_congr_ae (Filter.Eventually.of_forall hpt),
        integral_add i12 i3, integral_add i1 i2, h3, add_zero, integral_const_mul]
      rw [show (∫ t, ‖k (unitCircleParam t)‖ ^ 2 ∂AddCircle.haarAddCircle) = circleNormSq k
        from rfl, hkn, mul_one_div]
      rfl
    -- (2) the weighted inequality
    set τ : ℝ := 8 * C' + 1 with hτ
    have hτ0 : 0 < τ := by linarith
    have hwpt : ∀ t, ‖f (ϱ * unitCircleParam t)‖ ^ 2 ≤
        (1 + τ) * ‖c‖ ^ 2 * ‖k (ϱ * unitCircleParam t)‖ ^ 2 +
          (1 + 1 / τ) * 16 * ‖g (ϱ * unitCircleParam t)‖ ^ 2 := by
      intro t
      set w := (ϱ : ℂ) * unitCircleParam t
      have hw2 : ‖w‖ ^ 2 = 1 / q := by
        rw [norm_mul, norm_unitCircleParam, mul_one, Complex.norm_real,
          Real.norm_of_nonneg hϱ0.le, hϱsq]
      have hBw : ‖B w‖ ^ 2 ≤ 16 := by
        have h1 := norm_blaschke_le_four hq hq1 ha0 hw2
        have h2 : ‖B w‖ ≤ 4 := by
          rw [hB, norm_div, div_le_iff₀ (norm_pos_iff.mpr (hkne w (huϱ t)))]; exact h1
        nlinarith [norm_nonneg (B w)]
      rw [hdecomp w (huϱ t)]
      refine (norm_add_sq_le _ _ hτ0).trans ?_
      rw [norm_mul, norm_mul, mul_pow, mul_pow]
      have : 0 ≤ 1 + 1 / τ := by positivity
      nlinarith [mul_le_mul_of_nonneg_right hBw (sq_nonneg ‖g w‖)]
    have hkϱ : circleNormSq (fun z ↦ k (ϱ * z)) ≤ 2 / (1 - ‖a0‖ ^ 2) :=
      circleNormSq_kernel_scaled hq hq1 ha0
    have ckϱ : Continuous (fun t ↦ k (ϱ * unitCircleParam t)) :=
      (continuous_const.sub (continuous_const.mul (continuous_const.mul
        continuous_unitCircleParam))).inv₀ (fun t ↦ hkne _ (huϱ t))
    have cgϱ : Continuous (fun t ↦ g (ϱ * unitCircleParam t)) :=
      continuous_circle_quot σ D' ϱ (fun t ↦ hD'ne _ (huϱ t))
    have hweighted : circleNormSq (fun z ↦ f (ϱ * z)) ≤
        (1 + τ) * ‖c‖ ^ 2 * circleNormSq (fun z ↦ k (ϱ * z)) +
          (1 + 1 / τ) * 16 * circleNormSq (fun z ↦ g (ϱ * z)) := by
      have i1 : Integrable (fun t ↦ (1 + τ) * ‖c‖ ^ 2 * ‖k (ϱ * unitCircleParam t)‖ ^ 2)
          AddCircle.haarAddCircle := integrable_circle_real (continuous_const.mul (ckϱ.norm.pow 2))
      have i2 : Integrable (fun t ↦ (1 + 1 / τ) * 16 * ‖g (ϱ * unitCircleParam t)‖ ^ 2)
          AddCircle.haarAddCircle := integrable_circle_real (continuous_const.mul (cgϱ.norm.pow 2))
      have i12 : Integrable (fun t ↦ (1 + τ) * ‖c‖ ^ 2 * ‖k (ϱ * unitCircleParam t)‖ ^ 2 +
          (1 + 1 / τ) * 16 * ‖g (ϱ * unitCircleParam t)‖ ^ 2) AddCircle.haarAddCircle :=
        i1.add i2
      have := integral_mono_of_nonneg (Filter.Eventually.of_forall fun t ↦ sq_nonneg
        ‖f (ϱ * unitCircleParam t)‖) i12 (Filter.Eventually.of_forall hwpt)
      rw [integral_add i1 i2, integral_const_mul, integral_const_mul] at this
      exact this
    -- conclusion
    have hgϱ : circleNormSq (fun z ↦ g (ϱ * z)) ≤ C' * circleNormSq g := hIH
    have hfϱ : (fun z : ℂ ↦ ρ.eval ((ϱ : ℂ) * z) / (modelDen a).eval ((ϱ : ℂ) * z)) =
        fun z ↦ f (ϱ * z) := rfl
    rw [hfϱ]
    have hcg : 0 ≤ circleNormSq g := integral_nonneg fun t ↦ sq_nonneg _
    have hck : 0 ≤ ‖c‖ ^ 2 / (1 - ‖a0‖ ^ 2) := by
      have : ‖a0‖ ^ 2 < 1 := by nlinarith [norm_nonneg a0]
      positivity
    have hstep : (1 + 1 / τ) * 16 * C' ≤ 4 + 16 * C' := by
      have : 16 * C' / τ ≤ 2 := by rw [div_le_iff₀ hτ0]; nlinarith
      have e : (1 + 1 / τ) * 16 * C' = 16 * C' + 16 * C' / τ := by field_simp
      linarith
    have hfinal : 4 / 15 * (16 ^ (K + 1) - 1) = 4 + 16 * C' := by rw [hC', pow_succ]; ring
    rw [hfinal, show (f : ℂ → ℂ) = fun z ↦ ρ.eval z / (modelDen a).eval z from rfl, ← hf, hnorm]
    calc circleNormSq (fun z ↦ f (ϱ * z)) ≤ (1 + τ) * ‖c‖ ^ 2 * circleNormSq (fun z ↦ k (ϱ * z)) +
          (1 + 1 / τ) * 16 * circleNormSq (fun z ↦ g (ϱ * z)) := hweighted
      _ ≤ (1 + τ) * ‖c‖ ^ 2 * (2 / (1 - ‖a0‖ ^ 2)) + (1 + 1 / τ) * 16 * (C' * circleNormSq g) := by
          gcongr
      _ = (4 + 16 * C') * (‖c‖ ^ 2 / (1 - ‖a0‖ ^ 2)) + (1 + 1 / τ) * 16 * C' * circleNormSq g := by
          rw [hτ]; ring
      _ ≤ (4 + 16 * C') * (‖c‖ ^ 2 / (1 - ‖a0‖ ^ 2)) + (4 + 16 * C') * circleNormSq g := by
          gcongr
      _ = _ := by ring

end SymBoolFunc

end

theorem solution : type_of% @SymBoolFunc.model_space_scale_bound__sol := @SymBoolFunc.model_space_scale_bound__sol
