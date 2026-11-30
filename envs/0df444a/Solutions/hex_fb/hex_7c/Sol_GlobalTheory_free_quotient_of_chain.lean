-- Prove2me | solution 1 for GlobalTheory.free_quotient_of_chain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T07:01:05.507075+00:00
-- url     : https://prove2.me/submissions/1b61cc2d-b92d-4da3-921e-3def717b1c2c

import Mathlib
import Definitions.hex_8c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPowSmulMemRangeOfSurjectiveBaseChange
import Theorems.hex_4b.hex_e5.Thm_GlobalTheory_GenericFreeness_HasBasisAway_iSup
import Theorems.hex_6e.hex_97.Thm_GlobalTheory_GenericFreeness_HasBasisAway_comap
import Theorems.hex_fa.hex_73.Thm_GlobalTheory_GenericFreeness_HasBasisAway_quotient
import Theorems.hex_7a.hex_e8.Thm_GlobalTheory_GenericFreeness_hasBasisAway_of_free
import Theorems.hex_b0.hex_b8.Thm_GlobalTheory_GenericFreeness_HasBasisAway_free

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
open GenericFreeness
variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
namespace GlobalTheory
theorem _root_.solution (F : ℕ → Submodule R M) (hF : Monotone F) (htop : ⨆ d, F d = ⊤)
    (h : ∀ d, Module.Free R (F (d + 1) ⧸ (F d).submoduleOf (F (d + 1)))) :
    Module.Free R (M ⧸ F 0) := by
  have := HasBasisAway.iSup (a := 1) F hF fun d => by
    have h1 := (hasBasisAway_of_free (M := F (d + 1) ⧸ (F d).submoduleOf (F (d + 1))) 1).comap
      ((F d).submoduleOf (F (d + 1))).mkQ (mkQ_surjective _)
    rw [ker_mkQ] at h1
    have h2 := HasBasisAway.map (F (d + 1)).subtype (F d) h1
    rwa [range_subtype, sup_eq_right.2 (hF (Nat.le_succ d))] at h2
  rw [htop] at this
  exact this.quotient.free
end GlobalTheory
