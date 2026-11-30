-- Prove2me | Theorems.hex_2c.hex_c0.Thm_GlobalTheory_T_card_real_embeddings_eq_finrank
-- name    : GlobalTheory.T.card_real_embeddings_eq_finrank
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T02:18:38.147769+00:00
-- url     : https://prove2.me/theorems/2cc0d3df-e6b6-500a-ad09-aefdc7ce6d82
-- title:
--   T: card real embeddings eq finrank
-- statement:
--   The T construction uses the card real embeddings eq finrank property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/CardRealEmbeddingsEqFinrankStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/CardRealEmbeddingsEqFinrankStatement.lean#L8-L9

import Mathlib
import Definitions.hex_b0.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_CardRealEmbeddingsEqFinrank
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_9c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AbelContinuation
import Definitions.hex_35.hex_78.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_CongSubgroup
import Definitions.hex_78.hex_53.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_CardRealEmbeddingsEqFinrankStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.Units NumberField.Units.dirichletUnitTheorem GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Cones
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.card_real_embeddings_eq_finrank : ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F], Finite (F →+* ℝ) ∧ Nat.card (F →+* ℝ) = Module.finrank ℚ F := by sorry
