-- Prove2me | solution 3 for GlobalTheory.CompanionTheory.Loj.continuous_line
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:10:24.028286+00:00
-- url     : https://prove2.me/submissions/1906c0d2-743d-4e97-ad68-68787ee66ac0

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
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
