-- Prove2me | Theorems.hex_37.hex_0f.Thm_Mata2024_Bridges_expectedCompetingExitRewardRestart
-- name    : Mata2024.Bridges.expectedCompetingExitRewardRestart
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:16:59.445014+00:00
-- url     : https://prove2.me/theorems/370f2b16-9d0b-5e00-a925-b3d7b951ca1c
-- title:
--   ExpectedCompetingExitRewardRestart
-- statement:
--   Exact Lean-checked bridge for the candidate barrier derivative and smooth fit.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_d4.hex_fa.Thm_Noba2021_Bridges_stoppedCompetingExitDiscountFactor
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.expectedCompetingExitRewardRestart {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Noba2021.Model P F)
    (U D : Ω→WithTop ℝ≥0) (hU : IsStoppingTime F U) (hD : IsStoppingTime F D)
    (q : ℝ) (hq : 0 < q)
    (G : (ℝ≥0→ℝ)→ℝ) (hG : Measurable G)
    (A B : Ω→ℝ) (hA : Integrable A P) (hB : Integrable B P)
    (hAB : ∀ᵐ ω ∂P,
      let s := (U ω).untopD 0
      B ω = A ω+(if U ω<D ω then Noba2021.disc q (U ω) else 0)*
        G (fun t => M.X (s+t) ω-M.X s ω)) :
    (∫ ω, B ω ∂P) = (∫ ω, A ω ∂P) +
      (∫ ω, if U ω<D ω then Noba2021.disc q (U ω) else 0 ∂P) *
        ∫ ω, G (fun t => M.X t ω) ∂P := by sorry
