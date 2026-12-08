-- Prove2me | Theorems.hex_21.hex_26.Thm_Noba2018_Periodic_nextObservationWaitLaw
-- name    : Noba2018.Periodic.nextObservationWaitLaw
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T18:00:54.402805+00:00
-- url     : https://prove2.me/theorems/212638f0-e0aa-5334-9c1f-514f9bf27979
-- title:
--   Residual wait until the next Poisson observation
-- statement:
--   The first observation strictly after a deterministic time has rate-r exponential residual waiting time, as follows from the count-increment law.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem Noba2018.Periodic.nextObservationWaitLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω)}
    (L : SpectrallyNegativeLevy P 𝓕) (r : ℝ) (T : ℕ → Ω → ℝ≥0)
    (hT : IsObservationClock L r T)
    (hCount : ∀ ω n t, T n ω ≤ t ↔ n < count T t ω) (u : ℝ≥0) :
    HasLaw (fun ω => (T (count T u ω) ω : ℝ)-(u : ℝ)) (expMeasure r) P := by sorry
