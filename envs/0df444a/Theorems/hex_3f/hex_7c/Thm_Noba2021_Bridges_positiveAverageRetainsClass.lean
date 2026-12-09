-- Prove2me | Theorems.hex_3f.hex_7c.Thm_Noba2021_Bridges_positiveAverageRetainsClass
-- name    : Noba2021.Bridges.positiveAverageRetainsClass
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T17:28:22.934408+00:00
-- url     : https://prove2.me/theorems/3f7c909a-3292-510a-b19b-de2d3fafb90f
-- title:
--   Positive average preserves slopes and gives a locally regular payoff
-- statement:
--   One positive averaging step yields the two required primitive density relations, Lipschitz derivative and a uniform approximation error.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_d0.hex_c1.Thm_Noba2021_Bridges_positiveAverageDerivativeControl
import Theorems.hex_f4.hex_fd.Thm_Noba2021_Bridges_positiveIntervalAverageDerivative
import Theorems.hex_5b.hex_6f.Thm_Noba2021_Bridges_positiveIntervalAverageSlopes
import Theorems.hex_f2.hex_ba.Thm_Noba2021_Bridges_densityFromLocalLipschitz
import Theorems.hex_ef.hex_24.Thm_Noba2021_Bridges_controlSlopeConsequences
import Mathlib
open MeasureTheory Set Filter Noba2021
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.positiveAverageRetainsClass (w : ℝ → ℝ) (β ε : ℝ) (hβ : 0 < β) (hε : 0 < ε) (hw : Slopes w β) :
    let A (x : ℝ) := (∫ s in ε..2*ε, w (x+s))/ε
    let L : ℝ≥0 := ⟨β,hβ.le⟩
    Cline2 A (deriv A) (deriv (deriv A)) ∧ Slopes A β ∧
      LipschitzWith L A ∧ LipschitzWith (2*L/ε.toNNReal) (deriv A) ∧
      (∀ x, |A x-w x| ≤ 2*β*ε) := by sorry
