-- Prove2me | Theorems.hex_0f.hex_7d.Thm_GlobalTheory_CompanionTheory_Jp_CountRank_card_matrix_rank
-- name    : GlobalTheory.CompanionTheory.Jp.CountRank.card_matrix_rank
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T14:53:19.854061+00:00
-- url     : https://prove2.me/theorems/0f7d894e-70eb-4b6d-b6ab-7a5b895c56a3
-- title:
--   Count Rank: card matrix rank
-- statement:
--   The Count Rank construction uses the card matrix rank property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CardRankCompletionSymmetry.lean#L138-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CardRankCompletionSymmetry.lean#L138-L147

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

theorem GlobalTheory.CompanionTheory.Jp.CountRank.card_matrix_rank (n ρ : ℕ) :
    Nat.card {D : Matrix (Fin n) (Fin n) k // D.rank = ρ} =
      Nat.card {f : (Fin n → k) →ₗ[k] (Fin n → k) // finrank k (LinearMap.range f) = ρ} := by sorry
