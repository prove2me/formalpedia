-- Prove2me | Theorems.hex_0a.hex_53.Thm_GlobalTheory_CompanionTheory_Jp_CountRank_card_rank_eq
-- name    : GlobalTheory.CompanionTheory.Jp.CountRank.card_rank_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T14:53:21.387909+00:00
-- url     : https://prove2.me/theorems/0a53e8b0-9527-5005-8b42-bb163e653de8
-- title:
--   Count Rank: card rank eq
-- statement:
--   The Count Rank construction uses the card rank eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CardRankCompletionSymmetry.lean#L70-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CardRankCompletionSymmetry.lean#L70-L103

import Mathlib
import Definitions.hex_db.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JpUnif
import Definitions.hex_3b.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CardRankCompletionSymmetry
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.CompanionTheory.Jp
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Jp GlobalTheory.CompanionTheory.Jp.CountRank
open Module
variable {k : Type} [Field k] [Fintype k]

theorem GlobalTheory.CompanionTheory.Jp.CountRank.card_rank_eq {V : Type} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    {n ρ : ℕ} (hV : finrank k V = n) (hρ : ρ ≤ n) :
    Nat.card {f : V →ₗ[k] V // finrank k (LinearMap.range f) = ρ} =
      Nat.card {K : Submodule k V // finrank k K = n - ρ} *
        ∏ j ∈ Finset.range ρ, (Fintype.card k ^ n - Fintype.card k ^ j) := by sorry
