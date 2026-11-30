-- Prove2me | Theorems.hex_1d.hex_5f.Thm_AvramDividend_Classical_avram_p3_a_bvdrift_original_cofinal_mean_zero_generator_alignment
-- name    : AvramDividend.Classical.avram_p3_a_bvdrift_original_cofinal_mean_zero_generator_alignment
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-03T10:43:30.697603+00:00
-- url     : https://prove2.me/theorems/1d5f19f5-feb6-4cd4-ad17-9eec057bab35
-- title:
--   Original BV generator and global jump path from cofinal true-source residual means
-- statement:
--   For the original BV spectrally negative Levy process, on arbitrary cofinal deterministic horizons with the genuine physical residual integrable and mean zero, both the original physical generator formula and every actual-original-space drift-minus-marked-negative-jump interval identity hold together. The same Ω/P/filtration and compensated characteristic convention are retained, and no Standing assumption is added. GeneratorIntegrable is required only for the displayed generator expression.
-- source:
--   Conjunction of Proved c8ba98f0 original BV generator physical drift and Proved 31ea5690 cofinal source mean-zero exact original intervals; no new stochastic identity implicit.

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Theorems.hex_c8.hex_ba.Thm_AvramDividend_Classical_boundedVariation_generator_physical_drift_representation
import Theorems.hex_31.hex_ea.Thm_AvramDividend_Classical_avram_p3_a_bvdrift_original_cofinal_mean_zero_global_intervals

open MeasureTheory Filter Set Topology AvramDividend.Classical
open scoped NNReal ENNReal BigOperators

/-- BV original source generator physical drift and exact jump intervals follow
from cofinal integrable mean-zero genuine source residual conditions. -/

theorem AvramDividend.Classical.avram_p3_a_bvdrift_original_cofinal_mean_zero_generator_alignment
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hBV : X.BoundedVariation)
    (T : ℕ → ℝ≥0) (hT : ∀ t : ℝ≥0, ∃ n, t ≤ T n)
    (hInt : ∀ n : ℕ, Integrable (fun ω : Ω =>
      ((T n : ℝ) * X.drift - X.X (T n) ω) -
      (∑' (v : ℝ≥0),
        if 0 < v ∧ v ≤ T n then
          ENNReal.ofReal (Function.leftLim
            (fun z : ℝ≥0 => X.X z ω) v - X.X v ω)
        else 0).toReal) P)
    (hMean : ∀ n : ℕ, (∫ ω : Ω,
      (((T n : ℝ) * X.drift - X.X (T n) ω) -
      (∑' (v : ℝ≥0),
        if 0 < v ∧ v ≤ T n then
          ENNReal.ofReal (Function.leftLim
            (fun z : ℝ≥0 => X.X z ω) v - X.X v ω)
        else 0).toReal) ∂P) = 0)
    (w : ℝ → ℝ) (x : ℝ) (hGen : X.GeneratorIntegrable w x) :
    (X.generator w x = X.drift * deriv w x +
      ∫ y in Iio (0 : ℝ), w (x + y) - w x ∂X.ν) ∧
    ∀ᵐ ω ∂P, ∀ s t : ℝ≥0, s ≤ t →
      X.X t ω - X.X s ω =
        ((t : ℝ) - (s : ℝ)) * X.drift -
        (∫⁻ p,
          (if s < p.1 ∧ p.1 ≤ t then ENNReal.ofReal (-p.2) else 0) ∂
          ((Measure.count.restrict {u : ℝ≥0 | 0 < u ∧
            X.X u ω - Function.leftLim
              (fun v : ℝ≥0 => X.X v ω) u ≠ 0}).map
            (fun u : ℝ≥0 => (u,
              X.X u ω - Function.leftLim
                (fun v : ℝ≥0 => X.X v ω) u)))).toReal := by sorry
