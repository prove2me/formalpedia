-- Prove2me | solution 1 for GlobalTheory.GenericFreeness.isBasisAway_empty
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T01:26:34.70506+00:00
-- url     : https://prove2.me/submissions/6a9947a2-3179-45ef-b080-6bfa5de79faf

import Mathlib
import Definitions.hex_8c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPowSmulMemRangeOfSurjectiveBaseChange

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Submodule TensorProduct
open GlobalTheory
open GlobalTheory.GenericFreeness
variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
  {X : Type*} [AddCommGroup X] [Module R X]
namespace GlobalTheory.GenericFreeness
theorem _root_.solution (a : R) (P : Submodule R M) : IsBasisAway a P P ∅ :=
  ⟨Set.empty_subset _, linearIndepOn_empty _ _, fun m hm =>
    ⟨0, by simpa using hm⟩⟩
end GlobalTheory.GenericFreeness
