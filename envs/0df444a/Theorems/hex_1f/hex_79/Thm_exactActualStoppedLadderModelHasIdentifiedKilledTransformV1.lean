-- Prove2me | Theorems.hex_1f.hex_79.Thm_exactActualStoppedLadderModelHasIdentifiedKilledTransformV1
-- name    : exactActualStoppedLadderModelHasIdentifiedKilledTransformV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T23:54:00.955571+00:00
-- url     : https://prove2.me/theorems/1f7957ae-20dc-5bfa-bec8-047b0c3f5b37
-- title:
--   The actual stopped ladder determines its model's mixed Laplace transform
-- statement:
--   An equal whole stopped-path law transfers all surviving coordinate Laplace observations to the model, giving the real-part rate from the actual complex Laplace exponent.
-- source:
--   Kyprianou (2006), Chapter 7, Exercise 7.5

import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Theorems.hex_26.hex_04.Thm_Kyprianou_Ch06_WorkerC_inverseClockSurvivalAndMonotonicity
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Instances.NNReal.Lemmas
open Set Filter MeasureTheory ProbabilityTheory Kyprianou.Ch06
open scoped NNReal Topology ENNReal Classical
set_option autoImplicit false

theorem exactActualStoppedLadderModelHasIdentifiedKilledTransformV1
    {Ω Γ : Type} [MeasurableSpace Ω] [MeasurableSpace Γ]
    (P : Measure Ω) (Q : Measure Γ) [IsProbabilityMeasure Q]
    (X : NNReal → Ω → ℝ) (L : NNReal → Ω → NNReal)
    (Z : NNReal → Γ → NNReal × NNReal) (E : Γ → WithTop NNReal)
    (hM : ∀ᵐ w ∂P, ∀ t, 0 ≤ runningMaximum X t w)
    (hZ : ∀ t, Measurable (Z t)) (hE : Measurable E)
    (κ : ℂ → ℂ → ℂ)
    (hκ : ∀ (a b : ℂ), 0 ≤ a.re → 0 ≤ b.re → ∀ s : NNReal,
      (∫ w, let t := inverseLocalTime L s w
        if t = ⊤ then (0:ℂ) else Complex.exp (-
          (a*(↑((t.untopD 0:NNReal):ℝ):ℂ)+
           b*(↑(runningMaximum X (t.untopD 0) w):ℂ))) ∂P) =
        Complex.exp (-(↑(s:ℝ):ℂ)*κ a b)) :
    let D (w : Ω) := sSup ((fun t : NNReal => (L t w:WithTop NNReal)) '' univ)
    let Y (t : NNReal) (w : Ω) := ((inverseLocalTime L t w).untopD 0,
      (runningMaximum X ((inverseLocalTime L t w).untopD 0) w).toNNReal)
    let A (w : Ω) (t : NNReal) : WithTop NNReal × WithTop NNReal :=
      if (t:WithTop NNReal) < D w then (((Y t w).1:WithTop NNReal),((Y t w).2:WithTop NNReal))
      else (⊤,⊤)
    let B (w : Γ) (t : NNReal) : WithTop NNReal × WithTop NNReal :=
      if (t:WithTop NNReal) < E w then (((Z t w).1:WithTop NNReal),((Z t w).2:WithTop NNReal))
      else (⊤,⊤)
    Measurable A → Measure.map A P = Measure.map B Q →
    ∀ (a b : ℝ), 0 ≤ a → 0 ≤ b → ∀ t : NNReal,
      (∫ w, if (t:WithTop NNReal) < E w then
        Real.exp (-a*((Z t w).1:ℝ)-b*((Z t w).2:ℝ)) else 0 ∂Q) =
      Real.exp (-(t:ℝ)*(κ a b).re) := by sorry
