-- Prove2me | solution 1 for GlobalTheory.IrrSubImage.isSubquotient_subQuot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T10:58:44.942699+00:00
-- url     : https://prove2.me/submissions/61274593-0dc3-4a95-8177-0e1d57438ee1

import Mathlib
import Definitions.hex_84.hex_06.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsUnitarisableOfCharIff
import Definitions.hex_03.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubquotientSemisimpleRestriction

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL
open GlobalTheory GlobalTheory.IrrSubImage
variable {k H V Y Q : Type} [Field k] [Group H] [AddCommGroup V] [Module k V] [AddCommGroup Y]
  [Module k Y] [AddCommGroup Q] [Module k Q]
variable {G X : Type} [Group G] [AddCommGroup X] [Module k X]
namespace GlobalTheory.IrrSubImage
theorem _root_.solution {σ : Representation k G X} (M M' : Subrepresentation σ) :
    IsSubquotient (subQuot M M') σ :=
  ⟨M, ⟨Submodule.mkQ _, fun g => LinearMap.ext fun _ => rfl⟩, Submodule.mkQ_surjective _⟩
end GlobalTheory.IrrSubImage
