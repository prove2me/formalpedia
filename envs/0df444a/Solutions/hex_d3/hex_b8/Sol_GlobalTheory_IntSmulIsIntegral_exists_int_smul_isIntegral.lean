-- Prove2me | solution 1 for GlobalTheory.IntSmulIsIntegral.exists_int_smul_isIntegral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T08:43:28.106152+00:00
-- url     : https://prove2.me/submissions/54a6d79d-a868-485e-be12-7c719e86179d

import Mathlib
import Definitions.hex_9d.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIntSmulIsIntegral

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.IntSmulIsIntegral
namespace GlobalTheory.IntSmulIsIntegral
theorem _root_.solution {E : Type} [Field E] [NumberField E] (a : E) :
    ∃ d : ℤ, d ≠ 0 ∧ IsIntegral ℤ (d • a) := by
  have h : IsAlgebraic ℤ a :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ E).2 (Algebra.IsAlgebraic.isAlgebraic a)
  exact h.exists_integral_multiple
end GlobalTheory.IntSmulIsIntegral
