-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.BT.OrderApi.mem_augIdeal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T00:53:40.397603+00:00
-- url     : https://prove2.me/submissions/8e60b6a6-25a2-4545-a99c-a70d661369b8

import Mathlib
import Definitions.hex_cc.hex_39.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TranslateMemIndOrder

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT
variable {R : Type} [CommRing R] {T H : Type} [CommGroup T] [CommGroup H]
open GlobalTheory.CompanionTheory.Ar.BT.OrderApi
namespace GlobalTheory.CompanionTheory.Ar.BT.OrderApi
theorem _root_.solution (A : Subalgebra R (T → R)) (f : A) : f ∈ augIdeal A ↔ (f : T → R) 1 = 0 := Iff.rfl
end GlobalTheory.CompanionTheory.Ar.BT.OrderApi
