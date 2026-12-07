-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.Loj.continuous_line
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:40:14.562931+00:00
-- url     : https://prove2.me/submissions/122ffef8-dd66-4d30-95ae-ba1fdd41f3c3

import Mathlib
import Definitions.hex_fc.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LojasiewiczInequalityAnalytic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Metric
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Loj
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
theorem solution (y v : E) : Continuous (fun ζ : ℂ => y + ζ • v) := by 
  first | fun_prop | continuity | exact continuous_const | exact continuous_id | (refine continuous_pi fun _ => ?_; fun_prop)
