-- Prove2me | solution 1 for BOLDSelect.Balance.pairwise_exact_rate_legendre
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T13:10:06.721476+00:00
-- url     : https://prove2.me/submissions/0d89635e-cb88-4620-b20f-bbc350976b1e

import Theorems.hex_d5.hex_85.Thm_BOLDSelect_Balance_pairwise_exact_rate_at_balance
import Theorems.hex_a9.hex_27.Thm_BOLDSelect_Balance_cgf_deriv_strictMonoOn
import Theorems.hex_41.hex_79.Thm_BOLDSelect_Balance_legendre_logMGF_at_tilted_mean

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace BOLDSelect.Balance

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution {M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Fin M → Measure ℝ) (W : Fin M → ℕ → Ω → ℝ)
    (hW : ObsArray P F W) (x y : Fin M) (hxy : x ≠ y)
    (hndx : ∀ c : ℝ, F x {c}ᶜ ≠ 0) (hndy : ∀ c : ℝ, F y {c}ᶜ ≠ 0) (l₁ l₂ u : ℝ)
    (hl₁ : l₁ ∈ interior (integrableExpSet id (F x)))
    (hl₂ : l₂ ∈ interior (integrableExpSet id (F y)))
    (hux : deriv (cgf id (F x)) l₁ = u) (huy : deriv (cgf id (F y)) l₂ = u)
    (α₁ α₂ : ℝ) (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hbal : α₁ * l₁ + α₂ * l₂ = 0) (hl₂0 : 0 ≤ l₂)
    (m₁ m₂ : ℕ → ℕ)
    (hm₁ : Tendsto (fun n => (m₁ n : ℝ) / n) atTop (𝓝 α₁))
    (hm₂ : Tendsto (fun n => (m₂ n : ℝ) / n) atTop (𝓝 α₂)) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal (Real.exp (-(n * (α₁ * (BellWilliams2001.ThresholdPolicy.legendre
          (BellWilliams2001.ThresholdPolicy.logMGF (F x) id) u).toReal +
          α₂ * (BellWilliams2001.ThresholdPolicy.legendre
          (BellWilliams2001.ThresholdPolicy.logMGF (F y) id) u).toReal + η)))) ≤
          P {ω | (∑ k ∈ Finset.range (m₁ n), W x k ω) / (m₁ n) ≤
            (∑ k ∈ Finset.range (m₂ n), W y k ω) / (m₂ n)} ∧
        P {ω | (∑ k ∈ Finset.range (m₁ n), W x k ω) / (m₁ n) ≤
            (∑ k ∈ Finset.range (m₂ n), W y k ω) / (m₂ n)} ≤
          ENNReal.ofReal (Real.exp (-(n * (α₁ * (BellWilliams2001.ThresholdPolicy.legendre
            (BellWilliams2001.ThresholdPolicy.logMGF (F x) id) u).toReal +
            α₂ * (BellWilliams2001.ThresholdPolicy.legendre
            (BellWilliams2001.ThresholdPolicy.logMGF (F y) id) u).toReal - η)))) := by
  have hFx : IsProbabilityMeasure (F x) := by
    rw [← hW.law x 0]; exact Measure.isProbabilityMeasure_map (hW.meas x 0).aemeasurable
  have hFy : IsProbabilityMeasure (F y) := by
    rw [← hW.law y 0]; exact Measure.isProbabilityMeasure_map (hW.meas y 0).aemeasurable
  have h := pairwise_exact_rate_at_balance P F W hW x y hxy l₁ l₂ hl₁ hl₂
    (cgf_deriv_strictMonoOn (F x) hndx) (cgf_deriv_strictMonoOn (F y) hndy) α₁ α₂ hα₁ hα₂
    (hux.trans huy.symm) hbal hl₂0 m₁ m₂ hm₁ hm₂ η hη
  have ex : BellWilliams2001.ThresholdPolicy.legendre
      (BellWilliams2001.ThresholdPolicy.logMGF (F x) id) u =
      ((l₁ * u - cgf id (F x) l₁ : ℝ) : EReal) := by
    rw [← hux]; exact legendre_logMGF_at_tilted_mean (F x) l₁ hl₁
  have ey : BellWilliams2001.ThresholdPolicy.legendre
      (BellWilliams2001.ThresholdPolicy.logMGF (F y) id) u =
      ((l₂ * u - cgf id (F y) l₂ : ℝ) : EReal) := by
    rw [← huy]; exact legendre_logMGF_at_tilted_mean (F y) l₂ hl₂
  rw [ex, ey, EReal.toReal_coe, EReal.toReal_coe]
  filter_upwards [h] with n hn
  obtain ⟨h1, h2⟩ := hn
  have k1 : -((n : ℝ) * (α₁ * (l₁ * u - cgf id (F x) l₁) + α₂ * (l₂ * u - cgf id (F y) l₂) + η)) =
      n * (α₁ * cgf id (F x) l₁ + α₂ * cgf id (F y) l₂ - η) := by
    linear_combination (-(n : ℝ) * u) * hbal
  have k2 : -((n : ℝ) * (α₁ * (l₁ * u - cgf id (F x) l₁) + α₂ * (l₂ * u - cgf id (F y) l₂) - η)) =
      n * (α₁ * cgf id (F x) l₁ + α₂ * cgf id (F y) l₂ + η) := by
    linear_combination (-(n : ℝ) * u) * hbal
  rw [k1, k2]
  exact ⟨h1, h2⟩


