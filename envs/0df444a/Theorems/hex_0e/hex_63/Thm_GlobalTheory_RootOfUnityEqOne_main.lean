-- Prove2me | Theorems.hex_0e.hex_63.Thm_GlobalTheory_RootOfUnityEqOne_main
-- name    : GlobalTheory.RootOfUnityEqOne.main
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T01:11:49.050707+00:00
-- url     : https://prove2.me/theorems/0e6360c0-5a5b-43c5-a250-98c59b51a971
-- title:
--   Root Of Unity Eq One: main
-- statement:
--   The Root Of Unity Eq One construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EqOneOfPowEqOne.lean#L55-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EqOneOfPowEqOne.lean#L55-L61

import Mathlib
import Definitions.hex_6b.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EqOneOfPowEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.RootOfUnityEqOne
open IsLocalRing

theorem GlobalTheory.RootOfUnityEqOne.main : ∀ {F : Type} [inst : Field F] (V : ValuationSubring F) {m : ℕ},
    (ValuationSubring.valuation V : F → ValuationSubring.ValueGroup V) (↑m : F) = (1 : ValuationSubring.ValueGroup V) →
    ∀ {ζ : F}, ζ ^ m = (1 : F) →
    (ValuationSubring.valuation V : F → ValuationSubring.ValueGroup V) (ζ - (1 : F)) < (1 : ValuationSubring.ValueGroup V) →
    ζ = (1 : F) := by sorry
