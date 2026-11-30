-- Prove2me | solution 1 for GlobalTheory.GenericFreeness.IsBasisAway.linearIndepOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T06:44:49.585687+00:00
-- url     : https://prove2.me/submissions/500c8ce2-3fd8-4d92-9022-8f95e501d550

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
namespace IsBasisAway
theorem _root_.solution {a : R} {s : Set M}
    (h : IsBasisAway a (⊥ : Submodule R M) ⊤ s) : LinearIndepOn R id s :=
  LinearIndepOn.of_comp (⊥ : Submodule R M).mkQ h.2.1
end IsBasisAway
end GlobalTheory.GenericFreeness
