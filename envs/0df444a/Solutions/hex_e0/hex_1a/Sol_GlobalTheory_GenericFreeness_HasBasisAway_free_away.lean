-- Prove2me | solution 1 for GlobalTheory.GenericFreeness.HasBasisAway.free_away
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T14:18:15.83471+00:00
-- url     : https://prove2.me/submissions/fe2ee6ef-ef0c-4420-a38d-b034341cb081

import Mathlib
import Definitions.hex_8c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPowSmulMemRangeOfSurjectiveBaseChange
import Theorems.hex_9b.hex_fb.Thm_GlobalTheory_GenericFreeness_HasBasisAway_free_of_isLocalizedModule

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
theorem _root_.solution {a : R} (h : HasBasisAway a (⊥ : Submodule R M) ⊤) :
    Module.Free (Localization.Away a) (LocalizedModule.Away a M) :=
  h.free_of_isLocalizedModule (.powers a) (Submonoid.mem_powers a) _
    (LocalizedModule.mkLinearMap _ M)
end HasBasisAway
end GlobalTheory.GenericFreeness
