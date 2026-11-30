-- Prove2me | solution 1 for GlobalTheory.T.unit_logarithm_spanning
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T02:21:01.580973+00:00
-- url     : https://prove2.me/submissions/cba6009c-0255-406c-ae26-4dc96870628e

import Mathlib
import Definitions.hex_16.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitLogarithmSpanning
import Mathlib
import Definitions.hex_95.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitLogarithmSpanningStatement
import Theorems.hex_c1.hex_cf.Thm_GlobalTheory_UnitSpan_span_log_units


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [CommRing K] [IsDomain K] [CharZero K] [Module.Finite ℤ K] (c : (K →+* ℂ) → ℝ),
    (∀ τ, c ((starRingEnd ℂ).comp τ) = c τ) → ∑ᶠ τ, c τ = 0 →
    ∃ (m : ℕ) (a : Fin m → Kˣ) (r : Fin m → ℝ), ∀ τ, c τ = ∑ j, r j * Real.log (‖τ (a j : K)‖ ^ 2) := by
  first | exact @GlobalTheory.UnitSpan.span_log_units | exact GlobalTheory.UnitSpan.span_log_units | (intros; apply GlobalTheory.UnitSpan.span_log_units <;> assumption)
end _root_.GlobalTheory.T
