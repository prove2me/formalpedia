-- Prove2me | solution 1 for Kyprianou.Ch05.levyRationalPayoffAtStopV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T11:27:17.470083+00:00
-- url     : https://prove2.me/submissions/216149ae-5236-4b9c-bd0e-a43a39ab3a60

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Probability.Process.Stopping
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_44.hex_14.Def_Kyprianou_Ch03_CompletedNaturalFiltration
import Theorems.hex_21.hex_98.Thm_Kyprianou_Ch05_levyShiftedDelayedHitApproxV1
import Theorems.hex_08.hex_1b.Thm_Kyprianou_Ch05_rationalHitPayoffOfDelayedLimitsV1
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal
set_option autoImplicit false

/-- The explicit rational payoff evaluated on increments after a finite
stopping time equals the genuine discounted future hitting payoff almost surely. -/
theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (hX : IsLevyProcess X P)
    (hF : Kyprianou.Ch03.IsCompletedNaturalFiltration P X F)
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime F τ) (x : ℝ) :
    ∀ᵐ w ∂P, τ w ≠ ⊤ →
      let s := (τ w).untopD 0
      let A : ℝ≥0∞ := ⨅ j : ℕ, ⨆ n : ℕ, ⨅ q : ℚ,
        if 1 / ((j : ℝ≥0) + 1) ≤ Real.toNNReal q ∧
          |(X (s + Real.toNNReal q) w - X s w) - (x - X s w)| <
            1 / ((n : ℝ) + 1)
        then (Real.toNNReal q : ℝ≥0∞) else ⊤
      (if A = ⊤ then 0 else ENNReal.ofReal (Real.exp (-A.toReal))) =
        ⨆ u : Ioi (0 : ℝ≥0),
          if X (s + (u : ℝ≥0)) w = x
          then ENNReal.ofReal (Real.exp (-((u : ℝ≥0) : ℝ))) else 0 := by
  filter_upwards [Kyprianou.Ch05.levyShiftedDelayedHitApproxV1 P F X hX hF τ hτ x,
    hX.cadlag_ae] with w hw hc hf
  let s := (τ w).untopD 0
  let f : ℝ≥0 → ℝ := fun u => X (s + u) w
  have hr (t : ℝ≥0) : ContinuousWithinAt f (Ici t) t := by
    apply ContinuousWithinAt.comp ((hc (s + t)).1)
      ((continuous_const.add continuous_id).continuousWithinAt)
    intro u hu
    exact add_le_add_right hu s
  have h := Kyprianou.Ch05.rationalHitPayoffOfDelayedLimitsV1 f x hr (hw hf)
  simpa only [f, s, sub_sub_sub_cancel_right] using h
