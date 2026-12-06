-- Prove2me | Theorems.hex_01.hex_9e.Thm_GlobalTheory_ChainSplit_chain_split
-- name    : GlobalTheory.ChainSplit.chain_split
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:15:31.726481+00:00
-- url     : https://prove2.me/theorems/019e5f73-b74e-581e-8239-8de03c98eda8
-- title:
--   Chain Split: chain split
-- statement:
--   The Chain Split construction uses the chain split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiltrationDistinctCharactersSplit.lean#L72-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiltrationDistinctCharactersSplit.lean#L72-L126

import Mathlib
import Definitions.hex_17.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusThreeBlockApply
import Definitions.hex_bb.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiltrationDistinctCharactersSplit
import Theorems.hex_ba.hex_16.Thm_GlobalTheory_CuspGeneric_IsMir_succ
import Theorems.hex_08.hex_94.Thm_GlobalTheory_Eis_EisRegularAt_succ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.LeviBlockExponent GlobalTheory.IndJacBlock
open GlobalTheory GlobalTheory.ChainSplit
variable {V : Type} [AddCommGroup V] [Module ℂ V] {G : Type} [CommMonoid G]

theorem GlobalTheory.ChainSplit.chain_split : ∀ {V : Type} [AddCommGroup V] [Module ℂ V] {G : Type} [CommMonoid G] (ρ : G →* Module.End ℂ V)
    (M : ℕ) (S : Fin (M + 1) → Submodule ℂ V) (c : Fin M → G → ℂ), Monotone S → S 0 = ⊥ →
    (∀ t : Fin M, ∀ v ∈ S t.succ, ∀ g, ρ g v - c t g • v ∈ S t.castSucc) →
    (∀ s t, s ≠ t → ∃ g, c s g ≠ c t g) →
    ∀ v ∈ S (Fin.last M), ∃ w : Fin M → V, v = ∑ t, w t ∧ ∀ t g, ρ g (w t) = c t g • w t := by sorry
