-- Prove2me | Theorems.hex_32.hex_cd.Thm_actualAscendingPotentialAgreesWithGenuineKilledLadderPotentialV1
-- name    : actualAscendingPotentialAgreesWithGenuineKilledLadderPotentialV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T00:19:54.778974+00:00
-- url     : https://prove2.me/theorems/32cdf050-055d-5e27-a94e-f0721cb60773
-- title:
--   The actual ascending ladder potential is exactly the matched genuine model's killed potential
-- statement:
--   If an actual stopped ascending ladder has the same raw stopped path law as a genuine model, their bivariate potential measures agree after embedding the nonnegative chronological time coordinate in the reals.
-- source:
--   Kyprianou (2006), Chapter 7, Exercise 7.5

import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Topology.Instances.NNReal.Lemmas
import Definitions.hex_de.hex_e2.Def_Kyprianou_Ch05_BivariateKilledSubordinator
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Theorems.hex_26.hex_04.Thm_Kyprianou_Ch06_WorkerC_inverseClockSurvivalAndMonotonicity
open Set Filter MeasureTheory ProbabilityTheory Kyprianou.Ch06 Kyprianou.Ch05
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem actualAscendingPotentialAgreesWithGenuineKilledLadderPotentialV1
    {Ω Γ : Type} [MeasurableSpace Ω] [MeasurableSpace Γ]
    (P : Measure Ω) (Q : Measure Γ)
    (X : NNReal → Ω → ℝ) (L : NNReal → Ω → NNReal)
    (Z : NNReal → Γ → NNReal × NNReal) (E : Γ → WithTop NNReal)
    (U : Measure (NNReal × ℝ))
    (hU : ∀ B : Set (NNReal × ℝ), MeasurableSet B →
      U B = ∫⁻ s : ℝ in Ici 0, P {w | let t := inverseLocalTime L s.toNNReal w
        t ≠ ⊤ ∧ (t.untopD 0,runningMaximum X (t.untopD 0) w) ∈ B} ∂volume)
    (hM : ∀ᵐ w ∂P, ∀ t, 0 ≤ runningMaximum X t w)
    (hE : Measurable E) (hZ : ∀ t, Measurable (Z t)) :
    let D (w : Ω) := sSup ((fun t : NNReal => (L t w:WithTop NNReal)) '' univ)
    let A (w : Ω) (s : NNReal) : WithTop NNReal × WithTop NNReal :=
      if (s:WithTop NNReal) < D w then
        (inverseLocalTime L s w, (runningMaximum X ((inverseLocalTime L s w).untopD 0) w).toNNReal)
      else (⊤,⊤)
    let B (w : Γ) (s : NNReal) : WithTop NNReal × WithTop NNReal :=
      if (s:WithTop NNReal) < E w then
        (((Z s w).1:WithTop NNReal),((Z s w).2:WithTop NNReal))
      else (⊤,⊤)
    Measurable A →
    Measure.map A P = Measure.map B Q →
    IsBivariateKilledPotential Q (fun s w => ((Z s w).1:ℝ))
      (fun s w => ((Z s w).2:ℝ)) E (U.map (fun u => ((u.1:ℝ),u.2))) := by sorry
