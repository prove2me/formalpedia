-- Prove2me | Theorems.hex_06.hex_db.Thm_GlobalTheory_K5_DerExt_exists_extend_of_formallySmooth
-- name    : GlobalTheory.K5.DerExt.exists_extend_of_formallySmooth
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:44:03.131601+00:00
-- url     : https://prove2.me/theorems/06dbb188-635d-4987-b7f4-f4a4f98b50ee
-- title:
--   Der Ext: exists extend of formally Smooth
-- statement:
--   The Der Ext construction uses the exists extend of formally Smooth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsDerivationExtendPadicLaurentToClosure.lean#L10-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsDerivationExtendPadicLaurentToClosure.lean#L10-L73

import Mathlib
import Definitions.hex_1c.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IntegralLocallyConstCochainModPow
import Definitions.hex_21.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDerivationExtendPadicLaurentToClosure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.K5
noncomputable section
open GlobalTheory GlobalTheory.K5 GlobalTheory.K5.DerExt

theorem GlobalTheory.K5.DerExt.exists_extend_of_formallySmooth {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.FormallySmooth R S] [Algebra ℤ R] (D : Derivation ℤ R R) :
    ∃ D' : Derivation ℤ S S, ∀ r, D' (algebraMap R S r) = algebraMap R S (D r) := by sorry
