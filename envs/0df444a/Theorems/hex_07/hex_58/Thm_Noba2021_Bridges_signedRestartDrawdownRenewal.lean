-- Prove2me | Theorems.hex_07.hex_58.Thm_Noba2021_Bridges_signedRestartDrawdownRenewal
-- name    : Noba2021.Bridges.signedRestartDrawdownRenewal
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T16:27:58.607488+00:00
-- url     : https://prove2.me/theorems/07589262-486f-532e-bb50-c6bca73c92af
-- title:
--   Restarted positive or negative drawdown discounts multiply across the anchor
-- statement:
--   Construct the stopping time chronologically, use the càdlàg measurable future functional, and apply stopped renewal factorization.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_86.hex_87.Thm_Noba2021_Bridges_adaptedCadlagModification
import Theorems.hex_a9.hex_6d.Thm_Noba2021_Bridges_measurableReflectedExitFunctional
import Theorems.hex_db.hex_7f.Thm_Noba2021_Bridges_runningSupForCadlag
import Theorems.hex_0f.hex_96.Thm_Noba2021_Bridges_cadlagTimeShift
import Theorems.hex_f8.hex_f8.Thm_Noba2021_Bridges_restartDrawdownStoppingTime
import Theorems.hex_6e.hex_e7.Thm_Noba2021_Bridges_stoppedDiscountRenewal
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.signedRestartDrawdownRenewal {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime F τ)
    (q a m : ℝ) (hq : 0 < q) (ha : 0 ≤ a) :
    let A (p : ℝ≥0 → ℝ) := firstAbove (fun t (_ : Unit) => LevyExtrema.SBA.runSup p t-p t) a ()
    ∃ T : Ω → WithTop ℝ≥0, IsStoppingTime F T ∧
      (∀ ω, τ ω = ⊤ → T ω = ⊤) ∧
      (∀ᵐ ω ∂P, ∀ s : ℝ≥0, τ ω = (s:WithTop ℝ≥0) →
        let L : ℝ≥0∞ := A (fun u => m*(M.X (s+u) ω-M.X s ω))
        (T ω:ℝ≥0∞)=(s:ℝ≥0∞)+L) ∧
      (∫ ω, disc q (T ω) ∂P) =
        (∫ ω, disc q (τ ω) ∂P)*(∫ ω, disc q (A (fun u => m*M.X u ω)) ∂P) := by sorry
