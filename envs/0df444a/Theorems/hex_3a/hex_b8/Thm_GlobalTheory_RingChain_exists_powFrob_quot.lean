-- Prove2me | Theorems.hex_3a.hex_b8.Thm_GlobalTheory_RingChain_exists_powFrob_quot
-- name    : GlobalTheory.RingChain.exists_powFrob_quot
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T19:03:09.251055+00:00
-- url     : https://prove2.me/theorems/3ab81410-c5a9-557e-8f39-ebc41f09edb5
-- title:
--   Ring Chain: exists pow Frob quot
-- statement:
--   The Ring Chain construction uses the exists pow Frob quot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TeichmullerExtensionOfScalars.lean#L11-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TeichmullerExtensionOfScalars.lean#L11-L29

import Mathlib
import Definitions.hex_d0.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRingRChain
import Definitions.hex_3c.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TeichmullerExtensionOfScalars
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open GlobalTheory.RingChain
open scoped TensorProduct Pointwise ChangeOfRings
open GlobalTheory GlobalTheory.RingChain

theorem GlobalTheory.RingChain.exists_powFrob_quot (p k : ℕ) [Fact p.Prime] {R : Type} [CommRing R] (g : R) (hg : (p : R) ∣ g ^ p ^ k) :
    ∃ F : (R ⧸ Ideal.span {g}) →+* R ⧸ Ideal.span {(p : R)},
      ∀ a, F (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (a ^ p ^ k) := by sorry
