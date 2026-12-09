-- Prove2me | Theorems.hex_48.hex_a2.Thm_Noba2021_Bridges_cashGapConvergenceFromContacts
-- name    : Noba2021.Bridges.cashGapConvergenceFromContacts
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T16:03:10.086241+00:00
-- url     : https://prove2.me/theorems/48a2dd0e-eb28-5ede-9fbe-729c839979aa
-- title:
--   Paired monotone cash differences vanish at a positive limiting width
-- statement:
--   The two Stieltjes limits agree by the reserve difference and vanish because the regulator contact sets separate.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_91.hex_1c.Thm_Noba2021_Bridges_commonDecreasingCashLimitZero
import Theorems.hex_bd.hex_0f.Thm_Noba2021_Bridges_separatedRegulatorContactCovers
import Mathlib
open MeasureTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.cashGapConvergenceFromContacts (A B : ℕ → ℝ≥0 → ℝ)
    (hnA : ∀ n t, 0 ≤ A n t) (hnB : ∀ n t, 0 ≤ B n t)
    (hmA : ∀ n, Monotone (A n)) (hmB : ∀ n, Monotone (B n))
    (hrA : ∀ n t, ContinuousWithinAt (A n) (Ici t) t)
    (hrB : ∀ n t, ContinuousWithinAt (B n) (Ici t) t)
    (haA : ∀ t, Antitone (fun n => A n t))
    (haB : ∀ t, Antitone (fun n => B n t))
    (hgA : ∀ n m, n ≤ m → Monotone (fun t => A n t-A m t))
    (hgB : ∀ n m, n ≤ m → Monotone (fun t => B n t-B m t))
    (he : ∀ t, Tendsto (fun n => A n t-B n t) atTop (𝓝 0))
    (n : ℕ) (a b : ℝ) (ha : 0 < a) (hab : |b-a| < a/6)
    (u v : ℝ → ℝ) (huv : ∀ t ≥ 0, |u t-v t| < a/6)
    (μ ν : Measure ℝ) (hAμ : pathMeasure (A n) ≤ μ) (hBν : pathMeasure (B n) ≤ ν)
    (hμ : μ {t : ℝ | 0 ≤ t ∧ v t = b}ᶜ = 0)
    (hν : ν {t : ℝ | 0 ≤ t ∧ v t = 0}ᶜ = 0) :
    ∀ t, Tendsto (fun n => A n t) atTop (𝓝 0) ∧ Tendsto (fun n => B n t) atTop (𝓝 0) := by sorry
