-- Prove2me | solution 1 for GlobalTheory.FiniteOrderUnipotent.end_mul_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T09:38:05.36999+00:00
-- url     : https://prove2.me/submissions/ff0f228f-3a0c-48a2-af86-5478bf5045af

import Mathlib
import Definitions.hex_7b.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteOrderUnipotentAutDivisiblePrimaryEqId

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open GlobalTheory.FiniteOrderUnipotent
open Finset
variable {A : Type} [AddCommGroup A]
namespace GlobalTheory.FiniteOrderUnipotent
theorem _root_.solution (f h : AddMonoid.End A) (x : A) : (f * h) x = f (h x) := rfl
end GlobalTheory.FiniteOrderUnipotent
