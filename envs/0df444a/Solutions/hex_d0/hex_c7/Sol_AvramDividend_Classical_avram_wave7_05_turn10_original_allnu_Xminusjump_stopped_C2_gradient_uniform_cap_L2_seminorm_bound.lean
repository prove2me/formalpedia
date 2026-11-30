-- Prove2me | solution 1 for AvramDividend.Classical.avram_wave7_05_turn10_original_allnu_Xminusjump_stopped_C2_gradient_uniform_cap_L2_seminorm_bound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-03T09:32:23.336902+00:00
-- url     : https://prove2.me/submissions/014c7b06-b7d5-48b1-9b85-56cc71bb84c8

import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_0c.hex_22.Thm_AvramDividend_Classical_avram_wave7_05_turn7_original_allnu_Xminusjump_stopped_C2_gaussian_gradient_L2_isometry
import Theorems.hex_12.hex_17.Thm_AvramDividend_Classical_avram_wave7_05_turn10_original_allnu_Xminusjump_stopped_C2_gradient_uniform_cap_sigma_variance_bound
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Topology.Order.LeftRightLim

open MeasureTheory ProbabilityTheory Filter Topology AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option pp.explicit false
set_option pp.fullNames false
set_option pp.universes false

/-! Original source stopped C2 Gaussian gradient L2 bound from a uniform cap. -/
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (Y : SpectrallyNegativeLevy P 𝓕)
    (hYν : Y.ν = 0) (hYσ : Y.σ = X.σ)
    (Jsmall Jlarge : ℝ≥0 → Ω → ℝ)
    (hSourceDecomp : ∀ (t : ℝ≥0) (ω : Ω),
      X.X t ω = (t : ℝ) * X.c +
        (Y.X t ω - (t : ℝ) * Y.c) + Jsmall t ω + Jlarge t ω)
    (x : ℝ) (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy 𝓕 D)
    (w : ℝ → ℝ) (C : ℝ≥0∞)
    (hw : ContDiffOn ℝ 2 w {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C})
    (q : ℝ) (T : ℝ≥0)
    (τ : ℕ → Ω → ℝ≥0)
    (hτ : ∀ n, ∀ s : ℝ≥0,
      MeasurableSet[𝓕.rightCont s] {ω : Ω | τ n ω ≤ s})
    (B : ℕ → ℝ≥0) (hbounded : ∀ n ω, τ n ω ≤ B n)
    (h : ℕ → ℝ≥0) (hStep : ∀ n, h n ≤ T)
    (G : ℕ → Ω → ℝ)
    (hGsource : ∀ n, G n = stoppedValue (fun t ω =>
      if t ≤ T then
        (Real.exp (-(q * (t : ℝ))) *
          deriv w (Function.leftLim
            (fun s : ℝ≥0 => x + X.X s ω - rightLimit D s ω) t)) *
        (if (t : ℝ≥0∞) ≤ ruinTime X x D ω then (1 : ℝ) else 0)
      else 0) (fun ω => (τ n ω : WithTop ℝ≥0)))
    (K : ℝ) (hK : 0 ≤ K)
    (hGbound : ∀ n ω, |G n ω| ≤ K) :
    let M : ℝ≥0 → Ω → ℝ := fun t ω =>
      X.X t ω - (t : ℝ) * X.c - Jsmall t ω - Jlarge t ω
    let V : ℕ → Ω → ℝ := fun n ω =>
      M (τ n ω + h n) ω - M (τ n ω) ω
    ∀ n, eLpNorm (fun ω => G n ω * V n ω) (2 : ℝ≥0∞) P ≤
      ENNReal.ofReal (Real.sqrt ((T : ℝ) * X.σ ^ 2 * K ^ 2)) := by
  classical
  let M : ℝ≥0 → Ω → ℝ := fun t ω =>
    X.X t ω - (t : ℝ) * X.c - Jsmall t ω - Jlarge t ω
  let V : ℕ → Ω → ℝ := fun n ω =>
    M (τ n ω + h n) ω - M (τ n ω) ω
  change ∀ n, eLpNorm (fun ω => G n ω * V n ω) (2 : ℝ≥0∞) P ≤
    ENNReal.ofReal (Real.sqrt ((T : ℝ) * X.σ ^ 2 * K ^ 2))
  intro n
  have hOne :=
    avram_wave7_05_turn7_original_allnu_Xminusjump_stopped_C2_gaussian_gradient_L2_isometry
      X Y hYν hYσ Jsmall Jlarge hSourceDecomp x D hD w C hw
      q T (τ n) (hτ n) (B n) (hbounded n) (h n)
      (G n) (hGsource n) K hK (hGbound n)
  dsimp only at hOne
  have hMem : MemLp (fun ω => G n ω * V n ω) 2 P := hOne.1
  have hMoment :=
    avram_wave7_05_turn10_original_allnu_Xminusjump_stopped_C2_gradient_uniform_cap_sigma_variance_bound
      X Y hYν hYσ Jsmall Jlarge hSourceDecomp
      x D hD w C hw q T τ hτ B hbounded h hStep G hGsource K hK hGbound
  dsimp only at hMoment
  have hIntBound : (∫ ω, (G n ω * V n ω) ^ 2 ∂P) ≤
      (T : ℝ) * X.σ ^ 2 * K ^ 2 := hMoment n
  have hIntNonneg : 0 ≤ (∫ ω, (G n ω * V n ω) ^ 2 ∂P) :=
    integral_nonneg (fun ω => sq_nonneg _)
  have hL : eLpNorm (fun ω => G n ω * V n ω) (2 : ℝ≥0∞) P =
      ENNReal.ofReal
        ((∫ ω, (G n ω * V n ω) ^ 2 ∂P) ^ ((2 : ℝ)⁻¹)) := by
    have hh (ω : Ω) :
        ‖G n ω * V n ω‖ ^ (2 : ℝ≥0∞).toReal =
          (G n ω * V n ω) ^ 2 := by
      calc
        ‖G n ω * V n ω‖ ^ (2 : ℝ≥0∞).toReal =
            ‖G n ω * V n ω‖ ^ ((2 : ℕ) : ℝ) := by norm_num
        _ = ‖G n ω * V n ω‖ ^ (2 : ℕ) := by
          rw [Real.rpow_natCast]
        _ = (G n ω * V n ω) ^ 2 := by
          simpa only [Real.norm_eq_abs] using (sq_abs (G n ω * V n ω))
    have hEq :
        (∫ ω, ‖G n ω * V n ω‖ ^ (2 : ℝ≥0∞).toReal ∂P) =
          (∫ ω, (G n ω * V n ω) ^ 2 ∂P) :=
      integral_congr_ae (Filter.Eventually.of_forall hh)
    calc
      eLpNorm (fun ω => G n ω * V n ω) (2 : ℝ≥0∞) P =
          ENNReal.ofReal
            ((∫ ω, ‖G n ω * V n ω‖ ^ (2 : ℝ≥0∞).toReal ∂P) ^
              ((2 : ℝ≥0∞).toReal)⁻¹) :=
        hMem.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)
      _ = ENNReal.ofReal
            ((∫ ω, (G n ω * V n ω) ^ 2 ∂P) ^ ((2 : ℝ)⁻¹)) := by
        rw [hEq]
        norm_num
  rw [hL]
  have hRoot : (∫ ω, (G n ω * V n ω) ^ 2 ∂P) ^ ((2 : ℝ)⁻¹) ≤
      ((T : ℝ) * X.σ ^ 2 * K ^ 2) ^ ((2 : ℝ)⁻¹) :=
    Real.rpow_le_rpow hIntNonneg hIntBound (by norm_num)
  apply ENNReal.ofReal_le_ofReal
  simpa only [Real.sqrt_eq_rpow, one_div] using hRoot
