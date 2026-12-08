-- Prove2me | Theorems.hex_0e.hex_a1.Thm_Noba2018_Periodic_strict_ruin_stopping_time_of_adapted
-- name    : Noba2018.Periodic.strict_ruin_stopping_time_of_adapted
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T19:44:32.96491+00:00
-- url     : https://prove2.me/theorems/0ea14195-5dde-5721-90fd-2c5a1f7a7965
-- title:
--   Strict ruin is a stopping time in the usual filtration
-- statement:
--   Strict ruin is a stopping time in the usual filtration.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

open Noba2018.Periodic

/-- Adapted right-continuous reserves have a strict ruin stopping time in a
right-continuous filtration, even when the infimum is not itself negative. -/

theorem Noba2018.Periodic.strict_ruin_stopping_time_of_adapted {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (F : Filtration ℝ≥0 mΩ) [F.IsRightContinuous] (U : ℝ≥0 → Ω → ℝ)
    (hU : Adapted F U)
    (hR : ∀ ω t, ContinuousWithinAt (fun s => U s ω) (Ici t) t) :
    IsStoppingTime F (fun ω => ⨅ (t : ℝ≥0) (_ : U t ω < 0), (t : ℝ≥0∞)) := by sorry
