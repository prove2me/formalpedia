-- Prove2me | solution 1 for GlobalTheory.UltrametricLineBounds.norm_add_of_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T19:31:11.650394+00:00
-- url     : https://prove2.me/submissions/99f5c002-210d-447b-a9de-efe16f44b7d2

import Mathlib
import Definitions.hex_89.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormAddOfLt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.UltrametricLineBounds
variable {K : Type} [NormedField K] [IsUltrametricDist K]
namespace GlobalTheory.UltrametricLineBounds
theorem _root_.solution {a b : K} (h : ‖b‖ < ‖a‖) : ‖a + b‖ = ‖a‖ := by
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h.ne', max_eq_left h.le]
end GlobalTheory.UltrametricLineBounds
