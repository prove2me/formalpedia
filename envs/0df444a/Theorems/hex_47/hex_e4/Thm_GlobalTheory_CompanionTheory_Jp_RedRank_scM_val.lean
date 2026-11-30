-- Prove2me | Theorems.hex_47.hex_e4.Thm_GlobalTheory_CompanionTheory_Jp_RedRank_scM_val
-- name    : GlobalTheory.CompanionTheory.Jp.RedRank.scM_val
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T14:54:30.120413+00:00
-- url     : https://prove2.me/theorems/47e41ea2-9042-57af-96d7-cc1bc3f51f98
-- title:
--   Red Rank: sc M val
-- statement:
--   The Red Rank construction uses the sc M val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ReductionCorankEqRankLowerLeft.lean#L66-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ReductionCorankEqRankLowerLeft.lean#L66-L68

import Mathlib
import Definitions.hex_db.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JpUnif
import Definitions.hex_d0.hex_87.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ReductionCorankEqRankLowerLeft
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.CompanionTheory.Jp
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Jp GlobalTheory.CompanionTheory.Jp.RedRank

theorem GlobalTheory.CompanionTheory.Jp.RedRank.scM_val {L : Type} [Field L] {n : ℕ} (w : Lˣ) : (scM (n := n) w).1 = (w : L) • (1 : Matrix (Fin n) (Fin n) L) := by sorry
