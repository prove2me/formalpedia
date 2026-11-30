-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Loj.continuous_line
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:38:56.446706+00:00
-- url     : https://prove2.me/submissions/026ab49b-68e2-493c-8ae3-05d7d2e24f60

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
namespace GlobalTheory.CompanionTheory.Loj
theorem _root_.solution (y v : E) : Continuous (fun ζ : ℂ => y + ζ • v) := by fun_prop
end GlobalTheory.CompanionTheory.Loj
