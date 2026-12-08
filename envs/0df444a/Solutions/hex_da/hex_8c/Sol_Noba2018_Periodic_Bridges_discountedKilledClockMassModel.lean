-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.discountedKilledClockMassModel
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:51:26.370025+00:00
-- url     : https://prove2.me/submissions/19fcf36a-cfef-48a3-9ab8-3b37859d7da5

import Theorems.hex_fc.hex_55.Thm_Noba2018_Periodic_Bridges_survivalProbabilityAtOrigin
import Theorems.hex_cf.hex_a9.Thm_Noba2018_Periodic_Bridges_killedMassUniformSandwich
import Theorems.hex_11.hex_db.Thm_Noba2018_Periodic_Bridges_killedMassRectangle
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Distributions.Exponential
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (τ : ℝ → Ω → ℝ≥0∞)
    (hτ : ∀ y, Measurable (τ y)) (hMon : ∀ w, Monotone (fun y => τ y w))
    (q a : ℝ) (hq : 0 ≤ q) (ha : ∀ᵐ w ∂P, 0 < τ a w) :
    let M (r y : ℝ) := (P.prod (expMeasure r)).withDensity
      ({w : Ω × ℝ | ENNReal.ofReal w.2 < τ y w.1}.indicator
        (fun w : Ω × ℝ => ENNReal.ofReal (Real.exp (-q*w.2))))
    (∀ r > 0, ∀ y : ℝ, M r y univ ≤ 1) ∧
    (∀ r > 0, Monotone (fun y => (M r y).real univ)) ∧
      ∀ ε > 0, ∀ᶠ r in atTop, ∀ y ≥ a, |(M r y).real univ-1| < ε := by
  let M (r y : ℝ) := (P.prod (expMeasure r)).withDensity
      ({w : Ω × ℝ | ENNReal.ofReal w.2 < τ y w.1}.indicator
        (fun w : Ω × ℝ => ENNReal.ofReal (Real.exp (-q*w.2))))
  have hU (r : ℝ) (hr : 0 < r) (y : ℝ) : M r y univ ≤ 1 :=
    (Noba2018.Periodic.Bridges.killedMassRectangle P (τ y) (hτ y) q r 0 hq hr le_rfl).1
  have hM (r : ℝ) (hr : 0 < r) : Monotone (fun y => (M r y).real univ) := by
    intro x y hxy
    have H : M r x ≤ M r y := by
      apply withDensity_mono
      refine Eventually.of_forall (fun w => ?_)
      by_cases hw : ENNReal.ofReal w.2 < τ x w.1
      · have hy : ENNReal.ofReal w.2 < τ y w.1 := hw.trans_le (hMon w.1 hxy)
        have h1 : w ∈ {z : Ω × ℝ | ENNReal.ofReal z.2 < τ x z.1} := hw
        have h2 : w ∈ {z : Ω × ℝ | ENNReal.ofReal z.2 < τ y z.1} := hy
        rw [indicator_of_mem h1,indicator_of_mem h2]
      · have h1 : w ∉ {z : Ω × ℝ | ENNReal.ofReal z.2 < τ x z.1} := hw
        rw [indicator_of_notMem h1]
        exact zero_le
    exact ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (hU r hr y)) (H univ)
  refine ⟨hU,hM,?_⟩
  let F (δ : ℝ) := Real.exp (-q*δ)*P.real {w | ENNReal.ofReal δ < τ a w}
  have hF : Tendsto F (𝓝[>] (0:ℝ)) (𝓝 1) := by
    have h₁ : Tendsto (fun δ : ℝ => Real.exp (-q*δ)) (𝓝[>] (0:ℝ)) (𝓝 1) := by
      have h := (show Continuous (fun δ : ℝ => Real.exp (-q*δ)) by fun_prop).tendsto (0:ℝ)
      simpa only [mul_zero,Real.exp_zero] using h.mono_left nhdsWithin_le_nhds
    have h₂ := Noba2018.Periodic.Bridges.survivalProbabilityAtOrigin P (τ a) (hτ a) ha
    simpa only [one_mul,F] using h₁.mul h₂
  apply Noba2018.Periodic.Bridges.killedMassUniformSandwich (fun r y => (M r y).real univ) F a hF
  · intro r hr y hy
    exact ENNReal.toReal_le_of_le_ofReal (by norm_num) (by simpa using hU r hr y)
  · intro r hr y hy
    exact hM r hr hy
  · intro r hr δ hδ
    exact (Noba2018.Periodic.Bridges.killedMassRectangle P (τ a) (hτ a) q r δ hq hr hδ.le).2
