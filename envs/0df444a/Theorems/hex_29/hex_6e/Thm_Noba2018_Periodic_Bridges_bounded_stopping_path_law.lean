-- Prove2me | Theorems.hex_29.hex_6e.Thm_Noba2018_Periodic_Bridges_bounded_stopping_path_law
-- name    : Noba2018.Periodic.Bridges.bounded_stopping_path_law
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T18:41:02.428976+00:00
-- url     : https://prove2.me/theorems/296e2d82-4178-547c-a512-f565bc4cb62f
-- title:
--   Restricted path law at bounded stopping times
-- statement:
--   Use upper dyadic stopping grids, pointwise right-continuous limits, and cylinder measure uniqueness.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Probability.Process.Stopping
import Mathlib.Tactic
import Theorems.hex_68.hex_cd.Thm_AvramDividend_Classical_bounded_stopping_dyadic_grid_approximation
import Theorems.hex_ac.hex_6f.Thm_Noba2018_Periodic_Bridges_finite_grid_glue_restricted_law
import Theorems.hex_5c.hex_e1.Thm_Noba2018_Periodic_Bridges_common_law_of_almost_sure_limit
open MeasureTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.bounded_stopping_path_law {Ω I E : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace E]
    [PseudoMetricSpace E] [SecondCountableTopology E] [BorelSpace E] (P : Measure Ω) [IsFiniteMeasure P]
    (ν : Measure (I → E)) [IsFiniteMeasure ν] (𝓕 : Filtration ℝ≥0 mΩ)
    (Y : ℝ≥0 → Ω → I → E)
    (hYm : Measurable (fun z : ℝ≥0×Ω => Y z.1 z.2))
    (hYr : ∀ w i s, ContinuousWithinAt (fun t => Y t w i) (Ici s) s)
    (hLaw : ∀ s B, MeasurableSet[𝓕 s] B → (P.restrict B).map (Y s) = P B • ν)
    (S : Ω → ℝ≥0) (hmS : Measurable S)
    (hS : IsStoppingTime 𝓕 (fun w => (S w : WithTop ℝ≥0)))
    (M : ℝ≥0) (hM : ∀ w, S w ≤ M)
    (A : Set Ω) (hA : ∀ s : ℝ≥0, MeasurableSet[𝓕 s] (A ∩ {w | S w ≤ s})) :
    (P.restrict A).map (fun w => Y (S w) w) = P A • ν := by sorry
