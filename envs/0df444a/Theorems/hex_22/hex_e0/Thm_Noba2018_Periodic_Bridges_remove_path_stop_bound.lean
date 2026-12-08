-- Prove2me | Theorems.hex_22.hex_e0.Thm_Noba2018_Periodic_Bridges_remove_path_stop_bound
-- name    : Noba2018.Periodic.Bridges.remove_path_stop_bound
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T18:09:05.987479+00:00
-- url     : https://prove2.me/theorems/22e0672f-544e-5d24-b0d3-5a0ef8513dc7
-- title:
--   Localising a restricted restart law at a finite stopping time
-- statement:
--   Use bounded localisations on the events where the stopping time is at most an integer, and continuity from below.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Mathlib.Probability.Process.Stopping
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.Tactic
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.remove_path_stop_bound {Ω E : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) (ν : Measure E) (𝓕 : Filtration ℝ≥0 mΩ)
    (Y : ℝ≥0 → Ω → E)
    (hYm : Measurable (fun z : ℝ≥0×Ω => Y z.1 z.2))
    (hBounded : ∀ (S : Ω → ℝ≥0), Measurable S →
      IsStoppingTime 𝓕 (fun w => (S w : WithTop ℝ≥0)) →
      ∀ (M : ℝ≥0), (∀ w, S w ≤ M) →
      ∀ A : Set Ω, (∀ s : ℝ≥0, MeasurableSet[𝓕 s] (A ∩ {w | S w ≤ s})) →
      (P.restrict A).map (fun w => Y (S w) w) = P A • ν)
    (S : Ω → ℝ≥0) (hmS : Measurable S)
    (hS : IsStoppingTime 𝓕 (fun w => (S w : WithTop ℝ≥0)))
    (A : Set Ω) (hA : ∀ s : ℝ≥0, MeasurableSet[𝓕 s] (A ∩ {w | S w ≤ s})) :
    (P.restrict A).map (fun w => Y (S w) w) = P A • ν := by sorry
