-- Prove2me | solution 2 for GlobalTheory.SchwartzIntegralExchange.wt_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:30:12.950495+00:00
-- url     : https://prove2.me/submissions/7d7f9fc8-8597-41a1-85c8-945e73fd17db

import Mathlib
import Definitions.hex_5e.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzIntegralSuperposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory
open GlobalTheory.SchwartzIntegralExchange
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem solution (k n : ℕ) (w : SchwartzMap E ℂ) : wt k n w = wtFun k n w := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
