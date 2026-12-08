-- Prove2me | Theorems.hex_44.hex_e6.Thm_Noba2018_Periodic_Bridges_actual_earned_matches_canonical_path
-- name    : Noba2018.Periodic.Bridges.actual_earned_matches_canonical_path
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T19:56:16.082477+00:00
-- url     : https://prove2.me/theorems/44e61b8b-7be2-5597-8864-3150f79437f8
-- title:
--   Canonical path cash equals actual observed barrier cash
-- statement:
--   Canonical path cash equals actual observed barrier cash.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Definitions.hex_cb.hex_35.Def_Noba2018_Periodic_PathRestart
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open Noba2018.Periodic.PathRestart
open scoped NNReal ENNReal _root_.Classical
set_option autoImplicit false
noncomputable section

theorem Noba2018.Periodic.Bridges.actual_earned_matches_canonical_path {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (q x b : ℝ) (T : ℕ → Ω → ℝ≥0) (n : ℕ) (w : Ω) :
    (if (T n w : ℝ≥0∞) ≤ ruin L x T (barrierPayments L x b T) w then
      ENNReal.ofReal (Real.exp (-q*(T n w : ℝ))*barrierPayments L x b T n w) else 0) =
      pathBarrierEarned (fun t => L.X t w) (fun j => T j w) q x b n := by sorry
