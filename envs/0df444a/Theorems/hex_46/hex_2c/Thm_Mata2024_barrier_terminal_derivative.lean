-- Prove2me | Theorems.hex_46.hex_2c.Thm_Mata2024_barrier_terminal_derivative
-- name    : Mata2024.barrier_terminal_derivative
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T13:18:27.566169+00:00
-- url     : https://prove2.me/theorems/462c48c0-3632-503f-b3f0-5b8ba3cad411
-- title:
--   Equation 2.20: terminal occupation derivative
-- statement:
--   The right derivative of the expected discounted terminal occupation with respect to positive barrier equals the first upper payment transform times the killed upper-reflected resolvent of the payoff right derivative, divided by the renewal denominator.
-- source:
--   Mata López et al. (2024), arXiv:2306.12374v2, Equation (2.20).

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

namespace Mata2024

theorem barrier_terminal_derivative {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Base M) (q r β : ℝ) (hq : 0 < q) (hr : 0 < r) (hβ : 1 < β) (w : ℝ → ℝ) (hw : Payoff w (q+r) r β) (b x : ℝ) (hb : 0 < b) :
  let α := q+r;
    let A := fun a => fullOccupation M α x (barrier M a x) w;
    let den := 1 - nu M α b * nuX M α 0 b;
    Tendsto (fun ε : ℝ => (A (b+ε)-A b)/ε) (𝓝[>] 0)
      (𝓝 (nuX M α x b * Hres M α b (rightSlope w) b / den)) := by
  sorry

end Mata2024
