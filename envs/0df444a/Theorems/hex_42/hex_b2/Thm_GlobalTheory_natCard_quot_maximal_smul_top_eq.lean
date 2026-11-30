-- Prove2me | Theorems.hex_42.hex_b2.Thm_GlobalTheory_natCard_quot_maximal_smul_top_eq
-- name    : GlobalTheory.natCard_quot_maximal_smul_top_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:36:21.53483+00:00
-- url     : https://prove2.me/theorems/42b2cf27-81ad-4389-a816-16e5d0f0ab30
-- title:
--   Global Theory: nat Card quot maximal smul top eq
-- statement:
--   The Global Theory construction uses the nat Card quot maximal smul top eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NatCardQuotSmulTopLePowFinrank.lean#L8-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NatCardQuotSmulTopLePowFinrank.lean#L8-L23

import Mathlib
import Definitions.hex_5f.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NatCardQuotSmulTopLePowFinrank
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory
open TensorProduct

theorem GlobalTheory.natCard_quot_maximal_smul_top_eq {R M : Type} [CommRing R] [IsDomain R] [AddCommGroup M]
    [Module R M] [Module.Finite R M] [Module.Flat R M] (P : Ideal R) [P.IsMaximal] :
    Nat.card (M ⧸ (P • (⊤ : Submodule R M))) = Nat.card (R ⧸ P) ^ Module.finrank R M := by sorry
