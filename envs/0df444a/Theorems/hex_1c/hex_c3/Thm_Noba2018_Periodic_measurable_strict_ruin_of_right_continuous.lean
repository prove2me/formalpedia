-- Prove2me | Theorems.hex_1c.hex_c3.Thm_Noba2018_Periodic_measurable_strict_ruin_of_right_continuous
-- name    : Noba2018.Periodic.measurable_strict_ruin_of_right_continuous
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T18:00:32.903495+00:00
-- url     : https://prove2.me/theorems/1cc3bbc4-5917-5177-b294-2e800c9282ef
-- title:
--   Measurability of strict ruin for right-continuous reserves
-- statement:
--   An infimum over times of strictly negative reserves is measurable for measurable deterministic-time evaluations of a right-continuous reserve path. Countable rational times detect its strict sublevel events.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

open Noba2018.Periodic

/-- Countable time sampling detects first strict negativity of a right-continuous
controlled reserve, whether or not the infimum is itself a negative point. -/

theorem Noba2018.Periodic.measurable_strict_ruin_of_right_continuous {Ω : Type*} [MeasurableSpace Ω]
    (U : ℝ≥0 → Ω → ℝ)
    (hU : ∀ t, Measurable (U t))
    (hR : ∀ ω t, ContinuousWithinAt (fun s => U s ω) (Ici t) t) :
    Measurable (fun ω => ⨅ (t : ℝ≥0) (_ : U t ω < 0), (t : ℝ≥0∞)) := by sorry
