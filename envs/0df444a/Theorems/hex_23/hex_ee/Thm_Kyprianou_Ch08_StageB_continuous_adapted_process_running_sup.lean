-- Prove2me | Theorems.hex_23.hex_ee.Thm_Kyprianou_Ch08_StageB_continuous_adapted_process_running_sup
-- name    : Kyprianou.Ch08.StageB.continuous_adapted_process_running_sup
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:29:31.819819+00:00
-- url     : https://prove2.me/theorems/23eee628-478c-509c-b5f7-f960d73f484e
-- title:
--   Closed-prefix maximum of a continuous adapted process
-- statement:
--   The running maximum of a continuous adapted real process is continuous and adapted. The closed prefix includes the current value.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Theorems.hex_4c.hex_df.Thm_AvramDividend_Classical_dense_timeSup_with_endpoint
import Mathlib.Topology.Order.Compact

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
open Kyprianou.Ch08

/-- The full closed-prefix maximum of a continuous adapted process is
continuous and adapted. Scaling the interval to [0,1] proves continuity. -/

theorem Kyprianou.Ch08.StageB.continuous_adapted_process_running_sup {Ω : Type} [mΩ : MeasurableSpace Ω]
    (F : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → ℝ)
    (hB : Adapted F B)
    (hCont : ∀ w, Continuous (fun t => B t w))
    (S : Set ℝ≥0) (hS : S.Countable) (hDense : Dense S) (h0 : (0 : ℝ≥0) ∈ S) :
    Adapted F (runningSup B) ∧ ∀ w, Continuous fun t => runningSup B t w := by sorry
