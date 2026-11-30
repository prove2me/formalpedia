-- Prove2me | solution 1 for GlobalTheory.T.lojasiewicz_inequality_analytic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T01:37:50.472685+00:00
-- url     : https://prove2.me/submissions/7e268bd4-a155-456e-a793-7432397f0e76

import Mathlib
import Definitions.hex_fc.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LojasiewiczInequalityAnalytic
import Mathlib
import Definitions.hex_ca.hex_66.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LojasiewiczInequalityAnalyticStatement
import Theorems.hex_e9.hex_28.Thm_GlobalTheory_CompanionTheory_Loj_lojasiewicz


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (e : ℕ) (f g : (Fin e → ℂ) → ℂ) (x : Fin e → ℂ), AnalyticAt ℂ f x → AnalyticAt ℂ g x → (∀ᶠ y in nhds x, g y = 0 → f y = 0) → ∃ (N : ℕ) (C : ℝ), 0 < N ∧ ∀ᶠ y in nhds x, ‖f y‖ ^ N ≤ C * ‖g y‖ := by
  first | exact @GlobalTheory.CompanionTheory.Loj.lojasiewicz | exact GlobalTheory.CompanionTheory.Loj.lojasiewicz | (intros; apply GlobalTheory.CompanionTheory.Loj.lojasiewicz <;> assumption)
end _root_.GlobalTheory.T
