-- Prove2me | solution 1 for Kyprianou.Ch05.levyStoppedStateFutureProductV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T10:32:10.68729+00:00
-- url     : https://prove2.me/submissions/b01a14b3-edbb-481d-a222-8e73f652cbfe

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Process.Stopping
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_44.hex_14.Def_Kyprianou_Ch03_CompletedNaturalFiltration
import Theorems.hex_d2.hex_19.Thm_Kyprianou_Ch05_stoppedStateFutureProductFromRestrictedLawV1
import Theorems.hex_f4.hex_41.Thm_Kyprianou_Ch03_strongMarkovExtendedRestrictedPathV1
import Theorems.hex_19.hex_65.Thm_Kyprianou_Ch03_strongMarkovDeterministicRestrictedPathV1
import Theorems.hex_e9.hex_1e.Thm_Kyprianou_Ch02_aemeasurableWholePathOfIsLevyProcessV1
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false

/-- At an extended stopping time, the strong Markov restricted path law gives the product law of any stopped-measurable state and future increments on the finite-stop event. Apply the existing rectangle-law-to-product theorem. -/
theorem solution
    {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (hX : IsLevyProcess X P)
    (hF : Kyprianou.Ch03.IsCompletedNaturalFiltration P X F)
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime F τ)
    (s : Ω → ℝ≥0) (hs : ∀ w, τ w ≠ ⊤ → τ w = (s w : WithTop ℝ≥0))
    (H : Ω → E) (hH : Measurable[hτ.measurableSpace] H) :
    let μ := P.restrict {w | τ w ≠ ⊤}
    let Y := fun w u => X (s w + u) w - X (s w) w
    Measure.map (fun w => (H w, Y w)) μ =
      (Measure.map H μ).prod (Measure.map (fun w u => X u w) P) := by
  let B : Set Ω := {w | τ w ≠ ⊤}
  let μ := P.restrict B
  let Y := fun w u => X (s w + u) w - X (s w) w
  let ν := Measure.map (fun w u => X u w) P
  have hν : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map
    (Kyprianou.Ch02.aemeasurableWholePathOfIsLevyProcessV1 P X hX)
  have hm : Measurable H := hH.mono hτ.measurableSpace_le le_rfl
  obtain ⟨hY, hLaw⟩ := Kyprianou.Ch03.strongMarkovExtendedRestrictedPathV1
    P F X hX hF (Kyprianou.Ch03.strongMarkovDeterministicRestrictedPathV1 P F X hX hF)
    τ hτ s hs
  change Measure.map (fun w => (H w, Y w)) μ = (Measure.map H μ).prod ν
  apply Kyprianou.Ch05.stoppedStateFutureProductFromRestrictedLawV1 μ ν H Y hm.aemeasurable hY
  intro A hA
  have hpre : MeasurableSet (H ⁻¹' A) := hm hA
  have hcut : ∀ t : ℝ≥0, MeasurableSet[F t]
      (H ⁻¹' A ∩ {w | τ w ≤ (t : WithTop ℝ≥0)}) :=
    (hτ.measurableSet _).mp (hH hA) |>.2
  have h := hLaw (H ⁻¹' A) hcut
  change Measure.map Y (μ.restrict (H ⁻¹' A)) = μ (H ⁻¹' A) • ν
  rw [show μ = P.restrict B from rfl, Measure.restrict_restrict hpre,
    Measure.restrict_apply hpre]
  exact h

