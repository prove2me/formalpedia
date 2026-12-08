-- Prove2me | Theorems.hex_41.hex_98.Thm_Noba2018_Periodic_rightLimit_scaled_paid_before
-- name    : Noba2018.Periodic.rightLimit_scaled_paid_before
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T18:12:27.604487+00:00
-- url     : https://prove2.me/theorems/4198bd32-8912-5c9d-a5c5-31f72b19be42
-- title:
--   Right limit of scaled left-continuous periodic cash
-- statement:
--   The left-continuous classical paid process scaled by a constant has right limit equal to the scaled through-time periodic cash.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_69.hex_9d.Thm_Noba2018_Periodic_count_path_geometry
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

open Noba2018.Periodic
/-- The genuine right jump of the classical left-continuous analogue is the
gap between the original through and before cumulative cash sums. -/

theorem Noba2018.Periodic.rightLimit_scaled_paid_before {Ω : Type*} (T : ℕ → Ω → ℝ≥0) (a : ℕ → Ω → ℝ) (ω : Ω)
    (hmono : StrictMono (fun n => T n ω)) (htop : Tendsto (fun n => T n ω) atTop atTop)
    (ha : ∀ n, 0 ≤ a n ω) (c : ℝ) (hc : 0 ≤ c) (t : ℝ≥0) :
    rightLimit (fun s η => c*paidBefore T a s η) t ω = c*paid T a t ω := by sorry
