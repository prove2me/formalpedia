-- Prove2me | solution 1 for GlobalTheory.GenericFreeness.HasBasisAway.quotient
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T05:57:35.578968+00:00
-- url     : https://prove2.me/submissions/e27905a9-4967-48e8-b2f2-1816ec7fcca2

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
namespace HasBasisAway
theorem _root_.solution {a : R} {P : Submodule R M} (h : HasBasisAway a P ⊤) :
    HasBasisAway a (⊥ : Submodule R (M ⧸ P)) ⊤ := by
  have := HasBasisAway.map (a := a) P.mkQ ⊥ (by simpa using h)
  simpa using this
end HasBasisAway
end GlobalTheory.GenericFreeness
