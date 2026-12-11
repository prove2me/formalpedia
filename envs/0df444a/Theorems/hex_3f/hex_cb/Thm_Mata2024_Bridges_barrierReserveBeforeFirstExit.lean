-- Prove2me | Theorems.hex_3f.hex_cb.Thm_Mata2024_Bridges_barrierReserveBeforeFirstExit
-- name    : Mata2024.Bridges.barrierReserveBeforeFirstExit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:45:36.641693+00:00
-- url     : https://prove2.me/theorems/3fcb2a3e-3b99-54a7-b246-d6b5fca985a3
-- title:
--   BarrierReserveBeforeFirstExit
-- statement:
--   Exact checked support for the starting-reserve derivative in Lemma 3.3.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Mata2024.Bridges.barrierReserveBeforeFirstExit {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (b x : ℝ) (hb : 0<b) (hx : x∈Icc 0 b) :
    let T (ω : Ω) : ℝ≥0∞ := min (firstAbove (fun t w => x+M.X t w) b ω)
      (firstBelow (fun t w => x+M.X t w) 0 ω)
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,(t:ℝ≥0∞)<T ω → reserve M x (barrier M b x) t ω=x+M.X t ω := by sorry
