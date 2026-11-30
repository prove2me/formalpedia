-- Prove2me | solution 1 for Kyprianou.Ch05.levyDiscountedHitPathRepresentationV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T09:49:28.40434+00:00
-- url     : https://prove2.me/submissions/d3bf33dc-a89e-4309-8055-40b583a7e86d

import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Analysis.SpecialFunctions.Exp
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_44.hex_14.Def_Kyprianou_Ch03_CompletedNaturalFiltration
import Definitions.hex_9c.hex_c1.Def_Kyprianou_Ch03_EntryAndHittingTimes
import Theorems.hex_aa.hex_5e.Thm_Kyprianou_Ch03_closedHitDelayedApproxAEEqV1
import Theorems.hex_84.hex_ef.Thm_Kyprianou_Ch03_delayedOpenHitStoppingV1
import Theorems.hex_c4.hex_28.Thm_Kyprianou_Ch03_completedNaturalLevyFiltrationRightContinuous
import Theorems.hex_31.hex_28.Thm_Kyprianou_Ch05_jointRationalDelayedHitApproxMeasurableV1
import Theorems.hex_f7.hex_51.Thm_Kyprianou_Ch05_delayedOpenHitInfRationalV1
import Theorems.hex_e8.hex_23.Thm_Kyprianou_Ch05_discountedHitPayoffInfV1
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal
set_option autoImplicit false

/-- A single jointly measurable path functional represents the discounted positive hitting payoff for each target level almost surely. Use the Chapter 3 closed-hit approximation theorem and rational open-neighbourhood observations, then compose with the measurable discount. -/
theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → ℝ) (hX : IsLevyProcess X P)
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (hF : Kyprianou.Ch03.IsCompletedNaturalFiltration P X F) :
    ∃ g : ℝ × (ℝ≥0 → ℝ) → ℝ≥0∞, Measurable g ∧
      ∀ x : ℝ, ∀ᵐ w ∂P,
        g (x, fun t => X t w) =
          ⨆ t : Ioi (0 : ℝ≥0),
            if X t w = x then ENNReal.ofReal (Real.exp (-((t : ℝ≥0) : ℝ))) else 0 := by
  classical
  let A : ℝ × (ℝ≥0 → ℝ) → ℝ≥0∞ := fun p =>
    ⨅ j : ℕ, ⨆ n : ℕ, ⨅ q : ℚ,
      if 1 / ((j : ℝ≥0) + 1) ≤ Real.toNNReal q ∧
        |p.2 (Real.toNNReal q) - p.1| < 1 / ((n : ℝ) + 1)
      then (Real.toNNReal q : ℝ≥0∞) else ⊤
  let D : ℝ≥0∞ → ℝ≥0∞ := fun a =>
    if a = ⊤ then 0 else ENNReal.ofReal (Real.exp (-a.toReal))
  have hA : Measurable A := Kyprianou.Ch05.jointRationalDelayedHitApproxMeasurableV1
  have hD : Measurable D := by
    exact Measurable.ite (measurableSet_singleton ⊤) measurable_const
      (ENNReal.measurable_ofReal.comp
        (Real.continuous_exp.measurable.comp (measurable_neg.comp ENNReal.measurable_toReal)))
  refine ⟨D ∘ A, hD.comp hA, ?_⟩
  intro x
  have hrc := Kyprianou.Ch03.completedNaturalLevyFiltrationRightContinuous P X hX F hF
  have hs := Kyprianou.Ch03.closedHitDelayedApproxAEEqV1 P F X hX hF {x}
    isClosed_singleton (fun j n =>
      Kyprianou.Ch03.delayedOpenHitStoppingV1 P F X hX hF hrc _
        _ Metric.isOpen_thickening)
  filter_upwards [hs, hX.cadlag_ae] with w hw hc
  have he (j n : ℕ) :
      sInf ((fun t : ℝ≥0 => (t : WithTop ℝ≥0)) '' {t |
        1 / ((j : ℝ≥0) + 1) ≤ t ∧ X t w ∈
          Metric.thickening (1 / ((n : ℝ) + 1)) {x}}) =
      ⨅ q : ℚ, if 1 / ((j : ℝ≥0) + 1) ≤ Real.toNNReal q ∧
        |X (Real.toNNReal q) w - x| < 1 / ((n : ℝ) + 1)
        then (Real.toNNReal q : WithTop ℝ≥0) else ⊤ := by
    simpa only [Metric.thickening_singleton, Metric.mem_ball, Real.dist_eq] using
      Kyprianou.Ch05.delayedOpenHitInfRationalV1 (fun t => X t w)
        (Metric.thickening (1 / ((n : ℝ) + 1)) {x})
        Metric.isOpen_thickening (1 / ((j : ℝ≥0) + 1)) (fun t => (hc t).1)
  have heq : Kyprianou.Ch03.firstHittingTime X {x} w = A (x, fun t => X t w) := by
    rw [hw]
    change _ = (⨅ j : ℕ, ⨆ n : ℕ, ⨅ q : ℚ, if
      1 / ((j : ℝ≥0) + 1) ≤ Real.toNNReal q ∧
        |X (Real.toNNReal q) w - x| < 1 / ((n : ℝ) + 1)
      then (Real.toNNReal q : WithTop ℝ≥0) else ⊤)
    simp only [he]
  rw [Kyprianou.Ch05.discountedHitPayoffInfV1 (fun t => X t w) x]
  have hT : sInf ((fun t : ℝ≥0 => (t : WithTop ℝ≥0)) '' {t |
    0 < t ∧ X t w = x}) = Kyprianou.Ch03.firstHittingTime X {x} w := by
    simp only [Kyprianou.Ch03.firstHittingTime, mem_singleton_iff]
  rw [hT, heq]
  rfl

