-- Prove2me | solution 1 for GlobalTheory.EtC.MuTw.muVal_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T14:05:48.311385+00:00
-- url     : https://prove2.me/submissions/df97c8a4-b1b9-4cf3-864f-509480401f78

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_0c.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveMultiplicativeGroupSectionsUnits
import Definitions.hex_54.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MuValInjective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.MuTw
variable (q : ℕ) [NeZero q]
namespace GlobalTheory.EtC.MuTw
theorem _root_.solution (U : Scheme.{0}) : Function.Injective (muVal q (U := U)) := fun y y' h => by
  apply ULift.ext; apply Additive.toMul.injective; apply Subtype.ext; exact Units.ext h
end GlobalTheory.EtC.MuTw
