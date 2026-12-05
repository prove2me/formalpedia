-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.integral_limit_of_L2_bound_and_convergence_in_measure
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:12:34.961155+00:00
-- url     : https://prove2.me/submissions/d2e4099b-3895-4da8-9701-84344ee11c6f

import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic

open MeasureTheory Filter Set Topology
open scoped ENNReal
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {F : ℕ → Ω → ℝ} {G : Ω → ℝ}
    (hF : ∀ n, AEStronglyMeasurable (F n) P)
    (h : TendstoInMeasure P F atTop G) (C : ℝ) (hC : 0 < C)
    (hb : ∀ n, eLpNorm (F n) 2 P ≤ ENNReal.ofReal C) :
    Integrable G P ∧
      Tendsto (fun n => ∫ w, F n w ∂P) atTop (𝓝 (∫ w, G w ∂P)) := by
  have hG : AEStronglyMeasurable G P := h.aestronglyMeasurable hF
  have hG2 : MemLp G 2 P := ⟨hG,
    (eLpNorm_le_of_tendstoInMeasure (Eventually.of_forall hb) h hF).trans_lt
      ENNReal.ofReal_lt_top⟩
  have hG1 : Integrable G P := (memLp_one_iff_integrable).mp
    (hG2.mono_exponent (by norm_num))
  have hF1 (n : ℕ) : Integrable (F n) P := by
    refine (memLp_one_iff_integrable).mp (MemLp.mono_exponent
      (q := 2) ⟨hF n, (hb n).trans_lt ENNReal.ofReal_lt_top⟩ (by norm_num))
  have hUI : UnifIntegrable F 1 P := by
    intro ε hε
    let d := ε/C
    have hd : 0 < d := div_pos hε hC
    refine ⟨d^2, sq_pos_of_pos hd, ?_⟩
    intro n S hS hPS
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hS]
    have hm : AEStronglyMeasurable (F n) (P.restrict S) :=
      (hF n).mono_measure Measure.restrict_le_self
    have hHolder := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
      (μ := P.restrict S) (p := (1 : ℝ≥0∞)) (q := 2) (by norm_num) hm
    have hexp : (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal : ℝ) =
        (1/2 : ℝ) := by norm_num
    rw [hexp, Measure.restrict_apply_univ] at hHolder
    have hsqrt : (P S) ^ (1/2 : ℝ) ≤ ENNReal.ofReal d := by
      refine (ENNReal.rpow_le_rpow hPS (by norm_num)).trans_eq ?_
      calc
        (ENNReal.ofReal (d^2)) ^ (1/2 : ℝ) =
            ENNReal.ofReal ((d^2) ^ (1/2 : ℝ)) :=
          ENNReal.ofReal_rpow_of_nonneg (p := (1/2 : ℝ)) (sq_nonneg d) (by norm_num)
        _ = ENNReal.ofReal d := by
          congr 1
          rw [← Real.rpow_natCast d 2, ← Real.rpow_mul hd.le]
          norm_num
    calc
      _ ≤ eLpNorm (F n) 2 (P.restrict S) * (P S) ^ (1/2 : ℝ) := hHolder
      _ ≤ ENNReal.ofReal C * ENNReal.ofReal d := by
        gcongr
        exact (eLpNorm_restrict_le _ _ _ _).trans (hb n)
      _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_mul hC.le, show C*d = ε by dsimp [d]; field_simp]
  have hLp := tendsto_Lp_finite_of_tendstoInMeasure
    (p := (1 : ℝ≥0∞)) (by norm_num) (by norm_num) hF
    (memLp_one_iff_integrable.mpr hG1) hUI h
  refine ⟨hG1, tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  have hBound (n : ℕ) :
      ENNReal.ofReal (dist (∫ w, F n w ∂P) (∫ w, G w ∂P)) ≤
        eLpNorm (F n-G) 1 P := by
    rw [dist_eq_norm, ← integral_sub (hF1 n) hG1, eLpNorm_one_eq_lintegral_enorm]
    simpa only [Pi.sub_apply, Real.norm_eq_abs, Real.enorm_eq_ofReal_abs] using
      (enorm_integral_le_lintegral_enorm (μ := P) (F n-G))
  have hZero : Tendsto (fun n =>
      ENNReal.ofReal (dist (∫ w, F n w ∂P) (∫ w, G w ∂P))) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hLp
      (fun _ => bot_le) hBound
  have ht := (ENNReal.tendsto_toReal (by simp : (0 : ℝ≥0∞) ≠ ∞)).comp hZero
  change Tendsto (fun n => (ENNReal.ofReal
    (dist (∫ w, F n w ∂P) (∫ w, G w ∂P))).toReal) atTop (𝓝 (0 : ℝ≥0∞).toReal) at ht
  simpa only [ENNReal.toReal_ofReal dist_nonneg, ENNReal.toReal_zero] using ht
