-- Prove2me | solution 1 for GlobalTheory.GenericFreeness.HasBasisAway.free_tensor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T01:27:08.522535+00:00
-- url     : https://prove2.me/submissions/5d314991-1279-47b9-b409-8e36d0d54629

import Mathlib
import Definitions.hex_8c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPowSmulMemRangeOfSurjectiveBaseChange
import Theorems.hex_62.hex_8f.Thm_GlobalTheory_GenericFreeness_IsBasisAway_exists_basis_tensor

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
namespace GlobalTheory.GenericFreeness
namespace HasBasisAway
theorem _root_.solution {a : R} (h : HasBasisAway a (⊥ : Submodule R M) ⊤)
    (R' : Type*) [CommRing R'] [Algebra R R'] (ha : IsUnit (algebraMap R R' a)) :
    Module.Free R' (R' ⊗[R] M) := by
  obtain ⟨s, hs⟩ := h
  obtain ⟨b⟩ := hs.exists_basis_tensor R' ha
  exact .of_basis b
end HasBasisAway
end GlobalTheory.GenericFreeness
