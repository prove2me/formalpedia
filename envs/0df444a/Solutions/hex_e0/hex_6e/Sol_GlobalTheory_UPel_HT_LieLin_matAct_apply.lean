-- Prove2me | solution 1 for GlobalTheory.UPel.HT.LieLin.matAct_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T22:40:57.715108+00:00
-- url     : https://prove2.me/submissions/fc372ea0-8503-41c4-a1be-af84ede4d9a7

import Mathlib
import Definitions.hex_f0.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieRankAt
import Definitions.hex_9e.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatActApply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT GlobalTheory.UPel.HT.LieLin
open NumberField
namespace GlobalTheory.UPel.HT.LieLin
theorem _root_.solution {O B T : Type} [CommRing O] [CommRing B] [CommRing T] {n : ℕ}
    (M : O →+* Matrix (Fin n) (Fin n) B) (f : B →+* T) (c : O) (v : Fin n → T) :
    matAct M f c v = ((M c).map f).mulVec v := rfl
end GlobalTheory.UPel.HT.LieLin
