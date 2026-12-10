-- Prove2me | solution 1 for Mata2024.Bridges.discountedStitchedMeasure
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T18:44:32.133986+00:00
-- url     : https://prove2.me/submissions/fb292a9d-d72d-423e-a02c-4503598883c4

import Theorems.hex_ba.hex_48.Thm_Noba2021_Bridges_atomStieltjesBridge
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution (A : ℕ → StieltjesFunction ℝ) (hA : ∀ n t, t < 0 → A n t = 0)
    (τ : ℕ → ℝ) (hτ : StrictMono τ)
    (q : ℕ → ℝ) (w : ℕ → ℝ≥0∞) (D : ℝ → ℝ≥0∞) (hD : Measurable D)
    (hDisc : ∀ n s, 0 ≤ s → s < τ (n+1)-τ n →
       D (τ n+s) = w n * ENNReal.ofReal (Real.exp (-q n*s))) :
    let μ := Measure.sum (fun n => ((A n).measure.restrict (Iio (τ (n+1)-τ n))).map (fun s => τ n+s))
    (∫⁻ t,D t ∂μ) =
      ∑' n,w n * (∫⁻ s in Ico (0:ℝ) (τ (n+1)-τ n), ENNReal.ofReal (Real.exp (-q n*s)) ∂(A n).measure) := by
  dsimp only
  rw [lintegral_sum_measure]
  apply tsum_congr
  intro n
  let d := τ (n+1)-τ n
  have hD₁ : Measurable (fun s : ℝ => τ n+s) := measurable_const.add measurable_id
  rw [lintegral_map hD hD₁]
  have hN := (Noba2021.Bridges.atomStieltjesBridge (A n) (hA n)).2
  have hZero : (A n).measure.restrict (Ici (0:ℝ)) = (A n).measure := by
    apply Measure.restrict_eq_self_of_ae_mem
    exact (measure_eq_zero_iff_ae_notMem.mp hN).mono (fun s hs =>
      (show (0:ℝ) ≤ s from le_of_not_gt hs))
  have hs : (A n).measure.restrict (Iio d) = (A n).measure.restrict (Ico 0 d) := by
    conv_lhs => rw [← hZero,Measure.restrict_restrict measurableSet_Iio]
    congr 1
    ext t
    simp [and_comm]
  change (∫⁻ s in Iio d,D (τ n+s) ∂(A n).measure) = _
  rw [hs,← lintegral_const_mul]
  · apply setLIntegral_congr_fun measurableSet_Ico
    intro s hs
    exact hDisc n s hs.1 hs.2
  · exact ENNReal.measurable_ofReal.comp
      (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))
