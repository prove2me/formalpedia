-- Prove2me | solution 2 for GrothendieckPD.Digits.lemma_2_5
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-02T09:54:56.098097+00:00
-- url     : https://prove2.me/submissions/138a50a1-b979-41ca-bcbf-42db47f80926

import Mathlib
import Definitions.hex_84.hex_2f.Def_GrothendieckPD_Digits_FiniteGames
import Theorems.hex_0e.hex_40.Thm_GrothendieckPD_Digits_lemma_2_5_coeff_l1
import Theorems.hex_1a.hex_29.Thm_GrothendieckPD_Digits_lemma_2_5_coeff_integrable

open MeasureTheory Filter GrothendieckPD.Digits
open scoped BigOperators

namespace Lemma25

lemma power_series_of_l1 (a : ℕ → ℝ) (ha : Summable fun m => |a m|) :
    (∀ t : ℂ, ‖t‖ ≤ 1 → Summable fun m => ‖((a m : ℝ) : ℂ) * t ^ m‖) ∧
    TendstoUniformlyOn (fun N t => ∑ m ∈ Finset.range N, ((a m : ℝ) : ℂ) * t ^ m)
      (fun t => ∑' m, ((a m : ℝ) : ℂ) * t ^ m) atTop (Metric.closedBall 0 1) ∧
    DifferentiableOn ℂ (fun t => ∑' m, ((a m : ℝ) : ℂ) * t ^ m) (Metric.ball 0 1) := by
  have h2 : ∀ t : ℂ, ‖t‖ ≤ 1 → Summable fun m => ‖((a m : ℝ) : ℂ) * t ^ m‖ := by
    intro t ht
    refine ha.of_nonneg_of_le (fun _ => norm_nonneg _) fun m => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (norm_nonneg _) ht)
  have h3 : TendstoUniformlyOn (fun N t => ∑ m ∈ Finset.range N, ((a m : ℝ) : ℂ) * t ^ m)
      (fun t => ∑' m, ((a m : ℝ) : ℂ) * t ^ m) atTop (Metric.closedBall 0 1) := by
    refine tendstoUniformlyOn_tsum_nat ha fun m t ht => ?_
    rw [Metric.mem_closedBall, dist_zero_right] at ht
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (norm_nonneg _) ht)
  have h4 : DifferentiableOn ℂ (fun t => ∑' m, ((a m : ℝ) : ℂ) * t ^ m) (Metric.ball 0 1) := by
    let p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ (fun m => (a m : ℂ))
    have hrad : (1 : ENNReal) ≤ p.radius := by
      refine FormalMultilinearSeries.le_radius_of_bound p (∑' m, |a m|) fun m => ?_
      have hle : |a m| ≤ ∑' k, |a k| := ha.le_tsum m (fun _ _ => abs_nonneg _)
      simpa [p, FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs] using hle
    have hfps : HasFPowerSeriesOnBall (fun t => ∑' m, ((a m : ℝ) : ℂ) * t ^ m) p 0 1 := by
      refine ⟨hrad, by norm_num, fun {y} hy => ?_⟩
      simp only [Metric.mem_eball, edist_zero_right] at hy
      have hy' : ‖y‖ ≤ 1 := by
        have hlt : ‖y‖ < 1 := by
          rw [← ofReal_norm_eq_enorm, ← ENNReal.ofReal_one,
            ENNReal.ofReal_lt_ofReal_iff (by norm_num)] at hy
          exact hy
        exact hlt.le
      have hs : Summable fun m => ((a m : ℝ) : ℂ) * y ^ m := (h2 y hy').of_norm
      simpa [p, mul_comm] using hs.hasSum
    have hball : Metric.ball (0 : ℂ) 1 = Metric.eball (0 : ℂ) 1 := by
      ext z
      simp only [Metric.mem_ball, Metric.mem_eball, edist_dist, ← ENNReal.ofReal_one,
        ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1)]
    rw [hball]
    exact hfps.differentiableOn
  exact ⟨h2, h3, h4⟩

lemma scheme_l1 (n : ℕ) (S : GrothendieckLB.MixedScheme n) :
    (Summable fun m => |schemeCoeff S m|) ∧ (∑' m, |schemeCoeff S m| ≤ 1) := by
  let _ : MeasurableSpace S.Ω := S.mΩ
  let _ : IsProbabilityMeasure S.μ := S.prob
  have hbound : ∀ s : Finset ℕ, ∑ m ∈ s, |schemeCoeff S m| ≤ 1 := by
    intro s
    have hint : ∀ m ∈ s, Integrable (fun ω => |coeff m (S.F ω) (S.G ω)|) S.μ :=
      fun m _ => (GrothendieckPD.Digits.lemma_2_5_coeff_integrable n m S).abs
    calc
      ∑ m ∈ s, |schemeCoeff S m|
          = ∑ m ∈ s, ‖∫ ω, coeff m (S.F ω) (S.G ω) ∂S.μ‖ := by
            refine Finset.sum_congr rfl fun m _ => (Real.norm_eq_abs _).symm
      _ ≤ ∑ m ∈ s, ∫ ω, |coeff m (S.F ω) (S.G ω)| ∂S.μ := by
            refine Finset.sum_le_sum fun m _ => ?_
            simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun ω => coeff m (S.F ω) (S.G ω))
      _ = ∫ ω, (∑ m ∈ s, |coeff m (S.F ω) (S.G ω)|) ∂S.μ :=
            (integral_finsetSum s hint).symm
      _ ≤ ∫ _ω, (1 : ℝ) ∂S.μ := by
            refine integral_mono (integrable_finsetSum s hint) (integrable_const (1 : ℝ)) fun ω => ?_
            have h := GrothendieckPD.Digits.lemma_2_5_coeff_l1 n (S.F ω) (S.G ω) (S.sign_F ω) (S.sign_G ω)
            exact (h.1.sum_le_tsum s (fun m _ => abs_nonneg _)).trans h.2
      _ = 1 := by simp
  have hsum : Summable (fun m => |schemeCoeff S m|) :=
    summable_of_sum_le (fun m => abs_nonneg _) hbound
  exact ⟨hsum, hsum.tsum_le_of_sum_le hbound⟩

end Lemma25

theorem solution :
    (∀ (n : ℕ) (f g : (Fin n → ℝ) → ℝ), GrothendieckLB.IsSignFn f → GrothendieckLB.IsSignFn g →
      Summable (fun m => |coeff m f g|) ∧ ∑' m, |coeff m f g| ≤ 1) ∧
    (∀ c ∈ CSet, Memℓp c 1) ∧
    (∀ (n : ℕ) (f g : (Fin n → ℝ) → ℝ), GrothendieckLB.IsSignFn f → GrothendieckLB.IsSignFn g →
      (∀ t : ℂ, ‖t‖ ≤ 1 → Summable fun m => ‖((coeff m f g : ℝ) : ℂ) * t ^ m‖) ∧
      TendstoUniformlyOn (fun N t => ∑ m ∈ Finset.range N, ((coeff m f g : ℝ) : ℂ) * t ^ m)
        (fun t => ∑' m, ((coeff m f g : ℝ) : ℂ) * t ^ m) atTop (Metric.closedBall 0 1) ∧
      DifferentiableOn ℂ (fun t => ∑' m, ((coeff m f g : ℝ) : ℂ) * t ^ m) (Metric.ball 0 1)) ∧
    (∀ (n : ℕ) (S : GrothendieckLB.MixedScheme n),
      (Summable fun m => |schemeCoeff S m|) ∧ (∑' m, |schemeCoeff S m| ≤ 1) ∧
      (∀ t : ℂ, ‖t‖ ≤ 1 → Summable fun m => ‖((schemeCoeff S m : ℝ) : ℂ) * t ^ m‖) ∧
      TendstoUniformlyOn (fun N t => ∑ m ∈ Finset.range N, ((schemeCoeff S m : ℝ) : ℂ) * t ^ m)
        (fun t => ∑' m, ((schemeCoeff S m : ℝ) : ℂ) * t ^ m) atTop (Metric.closedBall 0 1) ∧
      DifferentiableOn ℂ (fun t => ∑' m, ((schemeCoeff S m : ℝ) : ℂ) * t ^ m)
        (Metric.ball 0 1)) := by
  refine ⟨GrothendieckPD.Digits.lemma_2_5_coeff_l1, ?_, ?_, ?_⟩
  · rintro c ⟨n, S, _, rfl⟩
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ENNReal).toReal)]
    simpa [Real.norm_eq_abs] using (Lemma25.scheme_l1 n S).1
  · intro n f g hf hg
    exact Lemma25.power_series_of_l1 (fun m => coeff m f g)
      (GrothendieckPD.Digits.lemma_2_5_coeff_l1 n f g hf hg).1
  · intro n S
    have hs := Lemma25.scheme_l1 n S
    have hp := Lemma25.power_series_of_l1 (schemeCoeff S) hs.1
    exact ⟨hs.1, hs.2, hp.1, hp.2.1, hp.2.2⟩
