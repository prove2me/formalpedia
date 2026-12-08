-- Prove2me | Theorems.hex_2a.hex_ee.Thm_Noba2018_Periodic_predictable_observation_measure_eq_of_rectangles
-- name    : Noba2018.Periodic.predictable_observation_measure_eq_of_rectangles
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T20:23:17.765551+00:00
-- url     : https://prove2.me/theorems/2aeeeb7a-8a49-50be-8e35-1ab5947a3ba2
-- title:
--   Predictable observation measure from its rectangle values
-- statement:
--   Predictable observation measure from its rectangle values.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Mathlib.Probability.Process.Predictable
import Mathlib.MeasureTheory.Measure.Prod

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

open Noba2018.Periodic

/-- Identify the expected finite-horizon observation clock on the predictable
σ-algebra. The finite interval count agrees with the intensity on past-event
rectangles; no marked-process construction is needed. -/

theorem Noba2018.Periodic.predictable_observation_measure_eq_of_rectangles {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (r : ℝ) (T : ℕ → Ω → ℝ≥0) (hT : IsObservationClock L r T)
    (H : ℝ≥0) (M : Measure ℝ≥0) [SFinite M]
    (hM0 : M {0} = 0) (hM : ∀ s : ℝ≥0, M (Ioi s) = (H-s : ℝ≥0))
    (hMtotal : M univ = (H : ℝ≥0∞))
    (hClock : ∀ s ≤ H, ∀ A : Set Ω, MeasurableSet[𝓕 s] A →
      (∑' n, P {ω | T n ω ∈ Ioc s H ∧ ω ∈ A}) =
        ((Real.toNNReal r : ℝ≥0∞) * (H-s : ℝ≥0)) * P A)
    (hExt : ∀ μ ν : @Measure (ℝ≥0 × Ω) 𝓕.predictable,
      μ univ ≠ ⊤ → μ univ = ν univ →
      (∀ A : Set Ω, MeasurableSet[𝓕 0] A → μ ({0} ×ˢ A) = ν ({0} ×ˢ A)) →
      (∀ s : ℝ≥0, ∀ A : Set Ω, MeasurableSet[𝓕 s] A →
        μ (Ioi s ×ˢ A) = ν (Ioi s ×ˢ A)) → μ = ν) :
    let m := (inferInstance : MeasurableSpace (ℝ≥0 × Ω))
    let obs : Measure (ℝ≥0 × Ω) :=
      Measure.sum fun n => (P.restrict {ω | T n ω ≤ H}).map (fun ω => (T n ω,ω))
    let vol : Measure (ℝ≥0 × Ω) := (Real.toNNReal r : ℝ≥0∞) • M.prod P
    @Measure.map _ _ m 𝓕.predictable id obs = @Measure.map _ _ m 𝓕.predictable id vol := by sorry
