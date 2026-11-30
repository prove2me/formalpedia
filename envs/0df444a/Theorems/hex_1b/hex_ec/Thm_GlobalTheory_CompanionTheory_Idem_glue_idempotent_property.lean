-- Prove2me | Theorems.hex_1b.hex_ec.Thm_GlobalTheory_CompanionTheory_Idem_glue_idempotent_property
-- name    : GlobalTheory.CompanionTheory.Idem.glue_idempotent_property
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:24:45.484051+00:00
-- url     : https://prove2.me/theorems/1beca919-7cf2-5958-8593-d9a2e49efd65
-- title:
--   Idem: glue idempotent property
-- statement:
--   The Idem construction uses the glue idempotent property property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IdempotentLocalInduction.lean#L8-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IdempotentLocalInduction.lean#L8-L55

import Mathlib
import Definitions.hex_b6.hex_b6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_Splits
import Definitions.hex_19.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdempotentLocalInduction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry CrystallineSemistableComparison CrystallineSemistableComparison.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Idem

theorem GlobalTheory.CompanionTheory.Idem.glue_idempotent_property :
    ∀ {S : Type} [CommRing S] (Q : S → Prop), Q 0 →
      (∀ e e' : S, IsIdempotentElem e → IsIdempotentElem e' → Q e → Q (e * e')) →
      (∀ e e' : S, IsIdempotentElem e → IsIdempotentElem e' → e * e' = 0 → Q e → Q e' →
        Q (e + e')) →
      (∀ m : Ideal S, m.IsMaximal → ∃ e, IsIdempotentElem e ∧ e ∉ m ∧ Q e) → Q 1 := by sorry
