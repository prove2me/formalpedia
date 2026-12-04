-- Prove2me | solution 1 for gaussianHighFrequencyCoefficientOfRealTripletV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T18:27:48.57362+00:00
-- url     : https://prove2.me/submissions/57c3d19a-e76b-4838-a61b-3483b4ee2ed1

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Theorems.hex_00.hex_a4.Thm_complexExponentialSemigroupParameterUniqueV1
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal
set_option autoImplicit false

private theorem compensatedLevyFourierJumpRateIsSubquadraticV1
    (ν : Measure ℝ) (hν : Integrable (fun x : ℝ => min (1:ℝ) (x^2)) ν) :
    Tendsto (fun θ : ℝ => (∫ x, (Complex.exp (Complex.I * ((θ*x : ℝ) : ℂ)) - 1 -
        (if |x| < 1 then Complex.I * ((θ*x : ℝ) : ℂ) else 0)) ∂ν) / ((θ^2 : ℝ) : ℂ))
      (comap (fun θ : ℝ => |θ|) atTop) (𝓝 0) := by
  let l := comap (fun θ : ℝ => |θ|) atTop
  let f (θ x : ℝ) := (Complex.exp (Complex.I * ((θ*x : ℝ) : ℂ)) - 1 -
        (if |x| < 1 then Complex.I * ((θ*x : ℝ) : ℂ) else 0)) / ((θ^2 : ℝ) : ℂ)
  have hL : Tendsto (fun θ : ℝ => |θ|) l atTop := tendsto_comap
  have h1 : ∀ᶠ θ : ℝ in l, 1 ≤ |θ| := hL.eventually (eventually_ge_atTop 1)
  have hN (r : ℝ) : ‖Complex.exp (Complex.I * (r : ℂ)) - 1‖ ≤ 2 := by
    calc
      _ ≤ ‖Complex.exp (Complex.I * (r : ℂ))‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by norm_num [Complex.norm_exp,Complex.mul_re]
  have hM (r : ℝ) : ‖Complex.I * (r:ℂ)‖ = |r| := by simp [norm_mul,Real.norm_eq_abs]
  have hlin (r : ℝ) : ‖Complex.exp (Complex.I * (r:ℂ)) - 1 - Complex.I * (r:ℂ)‖ ≤ 2 + |r| := by
    calc
      _ ≤ _ := norm_sub_le _ _
      _ ≤ _ := by rw [hM]; linarith [hN r]
  have hquad (r : ℝ) : ‖Complex.exp (Complex.I * (r:ℂ)) - 1 - Complex.I * (r:ℂ)‖ ≤ 3 * r^2 := by
    by_cases hr : |r| ≤ 1
    · have h := Complex.norm_exp_sub_one_sub_id_le (x := Complex.I * (r:ℂ)) (by rwa [hM])
      rw [hM,sq_abs] at h; nlinarith [sq_nonneg r]
    · nlinarith [hlin r, sq_abs r, (le_of_not_ge hr : 1 ≤ |r|), sq_nonneg (|r|-1)]
  have hA (θ x : ℝ) (ht : 1 ≤ |θ|) : ‖f θ x‖ ≤ 3 * min 1 (x^2) := by
    have hp : 0 < θ^2 := by nlinarith [sq_abs θ,sq_nonneg (|θ|-1)]
    dsimp [f]; rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hp.le]
    apply (div_le_iff₀ hp).2
    split_ifs with hx
    · rw [min_eq_right (by nlinarith [sq_abs x,sq_nonneg (1 - |x|),mul_nonneg (sub_nonneg.mpr hx.le) (add_nonneg (abs_nonneg x) zero_le_one)] : x^2 ≤ 1)]
      calc
        _ ≤ 3*(θ*x)^2 := hquad (θ*x)
        _ = _ := by ring
    · rw [sub_zero,min_eq_left (by nlinarith [sq_abs x,sq_nonneg (|x|-1),le_of_not_gt hx] : 1 ≤ x^2)]
      nlinarith [hN (θ*x),sq_abs θ,sq_nonneg (|θ|-1)]
  have hpt (x : ℝ) : Tendsto (fun θ => f θ x) l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.2
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (g := fun θ : ℝ => 2*(|θ|⁻¹)^2 + |x| * |θ|⁻¹)
    · filter_upwards [h1] with θ ht
      have ht' : 0 < |θ| := lt_of_lt_of_le zero_lt_one ht
      have hp : 0 < |θ|^2 := sq_pos_of_pos ht'
      dsimp [f]; rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg θ),← sq_abs θ]
      apply (div_le_iff₀ hp).2
      have hh : (2*(|θ|⁻¹)^2 + |x| * |θ|⁻¹) * |θ|^2 = 2 + |θ*x| := by
        rw [abs_mul]; field_simp [ht'.ne'] <;> ring
      rw [hh]
      split_ifs with hx
      · exact hlin _
      · rw [sub_zero]; linarith [hN (θ*x),abs_nonneg (θ*x)]
    · have hi := tendsto_inv_atTop_zero.comp hL
      simpa using ((hi.pow 2).const_mul 2).add (hi.const_mul |x|)
  have h := tendsto_integral_filter_of_dominated_convergence (l := l) (μ := ν) (F := f)
    (f := fun _ : ℝ => (0:ℂ)) (fun x => 3*min 1 (x^2))
    (Eventually.of_forall fun θ => (show Measurable (f θ) by
       have hm : Measurable (fun x : ℝ => if |x| < 1 then Complex.I * ((θ*x:ℝ):ℂ) else 0) :=
         Measurable.ite (measurableSet_lt (measurable_id.abs) measurable_const) (by fun_prop) measurable_const
       exact (((show Measurable (fun x : ℝ => Complex.exp (Complex.I * ((θ*x:ℝ):ℂ))) by fun_prop).sub measurable_const).sub hm).div measurable_const
       ).aestronglyMeasurable)
    (h1.mono fun θ ht => Eventually.of_forall (fun x => hA θ x ht))
    (hν.const_mul 3) (Eventually.of_forall hpt)
  simpa only [f, integral_div, integral_zero] using h

theorem solution
    {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → ℝ) (b : ℝ) (sigma2 : NNReal) (Pi : Measure ℝ)
    (Psi : ℝ → ℂ) (hTriplet : Kyprianou.Ch06.IsLevyKhintchineTriplet P X b sigma2 Pi)
    (hPsi : ∀ (t : NNReal) (θ : ℝ),
      (∫ w, Complex.exp (Complex.I * ((θ * X t w : ℝ) : ℂ)) ∂P) =
      Complex.exp (-((t : ℝ) : ℂ) * Psi θ)) :
    Tendsto (fun θ : ℝ => Psi θ / ((θ^2 : ℝ) : ℂ))
      (comap (fun θ : ℝ => |θ|) atTop) (𝓝 (((sigma2 : ℝ) / 2 : ℝ) : ℂ)) := by
  let l := comap (fun θ : ℝ => |θ|) atTop
  let J (θ : ℝ) : ℂ := ∫ x, (Complex.exp (Complex.I * ((θ*x : ℝ) : ℂ)) - 1 -
    (if |x| < 1 then Complex.I * ((θ*x : ℝ) : ℂ) else 0)) ∂Pi
  have hcanonical (θ : ℝ) : Psi θ = -(Complex.I * ((b * θ : ℝ) : ℂ) -
      (((sigma2 : ℝ) * θ ^ 2 / 2 : ℝ) : ℂ) + J θ) := by
    apply complexExponentialSemigroupParameterUniqueV1
    intro t ht
    have h := (hPsi t.toNNReal θ).symm.trans (hTriplet.2.2.2 t.toNNReal θ)
    simpa only [J,Real.coe_toNNReal t ht,neg_mul_neg] using h
  have hnon : 0 ≤ᵐ[Pi] (fun x : ℝ => min (1:ℝ) (x^2)) :=
    Eventually.of_forall (fun x => le_min zero_le_one (sq_nonneg x))
  have hInt : Integrable (fun x : ℝ => min (1:ℝ) (x^2)) Pi :=
    ⟨(show Measurable fun x : ℝ => min (1:ℝ) (x^2) by fun_prop).aestronglyMeasurable,
       (hasFiniteIntegral_iff_ofReal hnon).mpr hTriplet.2.1⟩
  have hJ : Tendsto (fun θ => J θ / ((θ^2 : ℝ) : ℂ)) l (𝓝 0) :=
    compensatedLevyFourierJumpRateIsSubquadraticV1 Pi hInt
  have hL : Tendsto (fun θ : ℝ => |θ|) l atTop := tendsto_comap
  have hinv : Tendsto (fun θ : ℝ => (θ:ℂ)⁻¹) l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.2
    simpa only [Function.comp_def,norm_inv,Complex.norm_real,Real.norm_eq_abs] using (tendsto_inv_atTop_zero.comp hL)
  have hc : Tendsto (fun _ : ℝ => (((sigma2 : ℝ)/2:ℝ):ℂ)) l (𝓝 (((sigma2 : ℝ)/2:ℝ):ℂ)) := tendsto_const_nhds
  have h := ((hinv.const_mul (-Complex.I * (b:ℂ))).add hc).sub hJ
  simp only [mul_zero, zero_add, sub_zero] at h
  apply h.congr'
  filter_upwards [hL.eventually (eventually_gt_atTop (0:ℝ))] with θ ht
  change -Complex.I * (b:ℂ) * (θ:ℂ)⁻¹ + (((sigma2:ℝ)/2:ℝ):ℂ) - J θ / ((θ^2:ℝ):ℂ) =
    Psi θ / ((θ^2 : ℝ) : ℂ)
  rw [hcanonical]
  have hθ : (θ:ℂ) ≠ 0 := by exact_mod_cast abs_pos.mp ht
  push_cast
  field_simp [hθ] <;> ring
