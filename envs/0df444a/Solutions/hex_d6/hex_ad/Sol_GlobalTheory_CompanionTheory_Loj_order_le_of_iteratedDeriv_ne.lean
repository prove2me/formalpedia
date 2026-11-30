-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Loj.order_le_of_iteratedDeriv_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:39:01.411035+00:00
-- url     : https://prove2.me/submissions/26b8fd0d-ec64-4d5d-acea-36d9b798a55b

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
theorem _root_.solution {h : ℂ → ℂ} {z : ℂ} (hh : AnalyticAt ℂ h z) {d : ℕ}
    (hd : iteratedDeriv d h z ≠ 0) : analyticOrderAt h z ≤ d := by
  by_contra hlt
  rw [not_le] at hlt
  have h1 : ((d + 1 : ℕ) : ℕ∞) ≤ analyticOrderAt h z := by
    simpa using Order.add_one_le_of_lt hlt
  exact hd ((natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hh).1 h1 d (Nat.lt_succ_self d))
end GlobalTheory.CompanionTheory.Loj
