-- Prove2me | solution 2 for Noba2018.Periodic.Bridges.subprobability_approximate_estimate
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-08T21:39:44.78328+00:00
-- url     : https://prove2.me/submissions/fc5e2bb5-1b38-48a5-8694-bfe68880cab4

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Tactic
open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

theorem solution {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (hm : μ univ ≤ 1) (f H : Ω → ℝ) (f₀ ε C : ℝ)
    (hf : Measurable f) (hH : Integrable H μ) (hε : 0 ≤ ε)
    (hbound : ∀ᵐ w ∂μ, |f w - f₀| ≤ ε + C * H w) :
    Integrable f μ ∧
    |(∫ w, f w ∂μ) - f₀| ≤ ε + C * (∫ w, H w ∂μ) + |f₀| * |μ.real univ - 1| := by
  haveI : IsFiniteMeasure μ := ⟨hm.trans_lt ENNReal.one_lt_top⟩
  -- The dominating function `ε + C * H` is integrable.
  have hg_int : Integrable (fun w => ε + C * H w) μ :=
    (integrable_const ε).add (hH.const_mul C)
  have hmeas : AEStronglyMeasurable (fun w => f w - f₀) μ :=
    (hf.sub_const f₀).aestronglyMeasurable
  -- Hence `f - f₀`, and therefore `f`, is integrable by domination.
  have hfg_int : Integrable (fun w => f w - f₀) μ :=
    hg_int.mono' hmeas (hbound.mono fun w hw => by
      simpa [Real.norm_eq_abs] using hw)
  have hf_int : Integrable f μ := by
    have h := hfg_int.add (integrable_const f₀)
    have heq : (fun w => f w - f₀) + (fun _ => f₀) = f := by
      funext w
      simp only [Pi.add_apply]
      ring
    rwa [heq] at h
  refine ⟨hf_int, ?_⟩
  -- Bounds for the total mass `m = μ.real univ`.
  have hm_le : μ.real univ ≤ 1 := by
    have h : (μ univ).toReal ≤ (1 : ℝ≥0∞).toReal :=
      ENNReal.toReal_mono ENNReal.one_ne_top hm
    simpa [Measure.real] using h
  have hm_nonneg : 0 ≤ μ.real univ := measureReal_nonneg
  -- Decompose the integral of `f`.
  have hconst : (∫ _w : Ω, f₀ ∂μ) = μ.real univ * f₀ := by
    rw [integral_const, smul_eq_mul]
  have hdecomp : (∫ w, f w ∂μ) - f₀
      = (∫ w, (f w - f₀) ∂μ) + f₀ * (μ.real univ - 1) := by
    have h1 : (∫ w, f w ∂μ) = (∫ w, (f w - f₀) ∂μ) + (∫ _w : Ω, f₀ ∂μ) := by
      rw [← integral_add hfg_int (integrable_const f₀)]
      apply integral_congr_ae
      filter_upwards with w
      ring
    rw [h1, hconst]
    ring
  -- Integral of the dominating function.
  have hg_int_eq : (∫ w, (ε + C * H w) ∂μ)
      = ε * μ.real univ + C * (∫ w, H w ∂μ) := by
    rw [integral_add (integrable_const ε) (hH.const_mul C),
      integral_const, integral_const_mul, smul_eq_mul, mul_comm ε]
  -- The main estimate.
  calc |(∫ w, f w ∂μ) - f₀|
      = |(∫ w, (f w - f₀) ∂μ) + f₀ * (μ.real univ - 1)| := by rw [hdecomp]
    _ ≤ |(∫ w, (f w - f₀) ∂μ)| + |f₀ * (μ.real univ - 1)| := abs_add_le _ _
    _ = |(∫ w, (f w - f₀) ∂μ)| + |f₀| * |μ.real univ - 1| := by
        rw [abs_mul]
    _ ≤ (∫ w, |f w - f₀| ∂μ) + |f₀| * |μ.real univ - 1| := by
        have h := abs_integral_le_integral_abs (μ := μ) (f := fun w => f w - f₀)
        linarith
    _ ≤ (∫ w, (ε + C * H w) ∂μ) + |f₀| * |μ.real univ - 1| := by
        have h := integral_mono_ae hfg_int.abs hg_int hbound
        linarith
    _ = ε * μ.real univ + C * (∫ w, H w ∂μ) + |f₀| * |μ.real univ - 1| := by
        rw [hg_int_eq]
    _ ≤ ε + C * (∫ w, H w ∂μ) + |f₀| * |μ.real univ - 1| := by
        have hεm : ε * μ.real univ ≤ ε := by
          calc ε * μ.real univ ≤ ε * 1 :=
                mul_le_mul_of_nonneg_left hm_le hε
            _ = ε := mul_one _
        linarith
