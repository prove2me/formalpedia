-- Prove2me | solution 1 for GlobalTheory.FinGL.GGFree.sg_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T04:49:49.460041+00:00
-- url     : https://prove2.me/submissions/fdfb6738-7bf5-4f75-a2d2-bae18ac2246b

import Mathlib
import Definitions.hex_d4.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SplitDoublingNBlock
import Definitions.hex_81.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsColReduced
import Definitions.hex_75.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WhittakerSpaceDimFiniteGLLeOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FinGL GlobalTheory.FinGL.GGFree
open GlobalTheory.FinGL Formalism.L2.DIV Module
variable {F : Type} [Field F] {r : ℕ}
namespace GlobalTheory.FinGL.GGFree
theorem _root_.solution (g : GL (Fin r) F) (a b : Fin r) :
    (sg g : Matrix (Fin r) (Fin r) F) a b = (g : Matrix (Fin r) (Fin r) F) b.rev a.rev := rfl
end GlobalTheory.FinGL.GGFree
