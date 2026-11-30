-- Prove2me | Theorems.hex_44.hex_b7.Thm_GlobalTheory_FactorCertificate_one_mem_span
-- name    : GlobalTheory.FactorCertificate.one_mem_span
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:45:16.054954+00:00
-- url     : https://prove2.me/theorems/44b70236-fef9-4ab7-bf1b-e19c6ba6c388
-- title:
--   Factor Certificate: one mem span
-- statement:
--   The Factor Certificate construction uses the one mem span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsSubringNoMonicFactorisationSpecialisation.lean#L61-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsSubringNoMonicFactorisationSpecialisation.lean#L61-L88

import Mathlib
import Definitions.hex_fc.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MonicFactorCoeffNatDegreeLe
import Definitions.hex_b4.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsSubringNoMonicFactorisationSpecialisation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory GlobalTheory.FactorCertificate

theorem GlobalTheory.FactorCertificate.one_mem_span {F : Type} [Field F] [IsAlgClosed F] (Φ : F[X][X]) (hΦ : Irreducible Φ)
    (a b m : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) :
    (1 : MvPolynomial (Unk a b m) F) ∈ Ideal.span (Set.range (eqn Φ a b m)) := by sorry
