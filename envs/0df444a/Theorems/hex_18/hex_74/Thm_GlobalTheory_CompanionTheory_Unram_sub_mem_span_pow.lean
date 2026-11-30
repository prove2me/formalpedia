-- Prove2me | Theorems.hex_18.hex_74.Thm_GlobalTheory_CompanionTheory_Unram_sub_mem_span_pow
-- name    : GlobalTheory.CompanionTheory.Unram.sub_mem_span_pow
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:17:50.551746+00:00
-- url     : https://prove2.me/theorems/1874dd35-059d-5e53-8d1a-9d7789776eb6
-- title:
--   Unram: sub mem span pow
-- statement:
--   The Unram construction uses the sub mem span pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnramifiedDictionaryPartB.lean#L9-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnramifiedDictionaryPartB.lean#L9-L40

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_41.hex_30.Def_GroundTheory_LocalFields_Integers
import Definitions.hex_e3.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedDictionaryPartB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel PositivityTheory.Rg.Tf.Loc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Unram

theorem GlobalTheory.CompanionTheory.Unram.sub_mem_span_pow {O : Type*} [CommRing O] (τ : O →+* O) (π : O) (q : ℕ)
    (hτπ : τ π = π) (hq : (q : O) ∈ Ideal.span {π})
    (hpow : ∀ x : O, x ^ q - x ∈ Ideal.span {π})
    (h1 : ∀ x : O, τ x - x ∈ Ideal.span {π}) (m : ℕ) (hm : 1 ≤ m) :
    ∀ x : O, τ x - x ∈ (Ideal.span {π}) ^ m := by sorry
