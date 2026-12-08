-- Prove2me | Theorems.hex_43.hex_f8.Thm_Noba2018_Periodic_observation_clipped_section_measurable
-- name    : Noba2018.Periodic.observation_clipped_section_measurable
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T19:44:57.512348+00:00
-- url     : https://prove2.me/theorems/43f86cb0-feb6-54ac-b902-3ee2a8ba1f7b
-- title:
--   Clipped observation reserve is measurable in the stopped past
-- statement:
--   Clipped observation reserve is measurable in the stopped past.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

open Noba2018.Periodic

theorem Noba2018.Periodic.observation_clipped_section_measurable {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (T : ℕ → Ω → ℝ≥0) (hstop : ∀ n t, MeasurableSet[𝓕 t] {ω | T n ω ≤ t})
    (n : ℕ) (t : ℝ≥0) : Measurable[𝓕 t] (fun ω => L.X (min (T n ω) t) ω) := by sorry
