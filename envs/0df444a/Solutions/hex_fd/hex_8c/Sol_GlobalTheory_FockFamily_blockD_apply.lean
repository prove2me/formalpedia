-- Prove2me | solution 1 for GlobalTheory.FockFamily.blockD_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T04:08:18.97648+00:00
-- url     : https://prove2.me/submissions/8c0dc894-c279-499f-a87c-6a6289a86f4e

import Mathlib
import Definitions.hex_0f.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairInfApply
import Definitions.hex_a5.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockFormApply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FockFamily
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
namespace GlobalTheory.FockFamily
theorem _root_.solution (J : (V × V) →ₗ[ℝ] (V × V)) (q : V) : blockD J q = (J (0, q)).2 := rfl
end GlobalTheory.FockFamily
