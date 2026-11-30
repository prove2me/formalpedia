-- Prove2me | solution 1 for GlobalTheory.T.exists_injective_adicCompletion_map_of_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-25T03:19:19.266936+00:00
-- url     : https://prove2.me/submissions/f5904ec9-c847-4d46-b654-9dcab72e181c

import Mathlib
import Definitions.hex_c1.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsInjectiveAdicCompletionMapOfFinite
import Definitions.hex_ba.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsInjectiveAdicCompletionMapOfFiniteStatement
import Theorems.hex_80.hex_86.Thm_GlobalTheory_adicCompletion_injective_ringHom_of_finite


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D N : Type) [CommRing D] [CommRing N] [IsNoetherianRing D] [Algebra D N] [Module.Finite D N], Function.Injective (algebraMap D N) → ∀ J : Ideal D, ∃ f : AdicCompletion J D →+* AdicCompletion (J.map (algebraMap D N)) N, Function.Injective f := by
  first | exact @GlobalTheory.adicCompletion_injective_ringHom_of_finite | exact GlobalTheory.adicCompletion_injective_ringHom_of_finite | (intros; apply GlobalTheory.adicCompletion_injective_ringHom_of_finite <;> assumption)
end _root_.GlobalTheory.T
