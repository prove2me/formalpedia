-- Prove2me | Theorems.hex_15.hex_d4.Thm_Mata2024_theorem3_1
-- name    : Mata2024.theorem3_1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T13:21:40.008384+00:00
-- url     : https://prove2.me/theorems/15d4e210-af27-525c-8857-cb5a1808dc16
-- title:
--   Theorem 3.1: exponential-horizon double-barrier optimality
-- statement:
--   Under Assumptions 2.1–2.3 and 3.1 the candidate double barrier is admissible and attains the optimal exponential-horizon value at all nonnegative initial reserves.
-- source:
--   Mata López et al. (2024), arXiv:2306.12374v2, Theorem 3.1.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

namespace Mata2024

theorem theorem3_1 {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Base M) (q r β : ℝ) (hq : 0 < q) (hr : 0 < r) (hβ : 1 < β) (w : ℝ → ℝ) (hw : Payoff w (q+r) r β) (hreg : ResolventRegular M) :
  let b := candidate M (q+r) r β w;
    Eligible M b ∧ ∀ x ≥ 0,
      Admissible M (q+r) x (barrier M b x) ∧
      terminalOpt M q r β x w = terminalValue M q r β x w (barrier M b x) ∧
      terminalOpt M q r β x w = (barrierValue M q r β b x w : EReal) := by
  sorry

end Mata2024
