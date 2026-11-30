-- Prove2me | Theorems.hex_25.hex_b0.Thm_GlobalTheory_CompanionTheory_MultiSeg_Rank_mem_word
-- name    : GlobalTheory.CompanionTheory.MultiSeg.Rank.mem_word
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T20:06:33.681644+00:00
-- url     : https://prove2.me/theorems/25b00c04-fd94-4682-b7d6-791312791578
-- title:
--   Rank: mem word
-- statement:
--   The Rank construction uses the mem word property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ShuffleWeightSquareLengthLt.lean#L35-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ShuffleWeightSquareLengthLt.lean#L35-L36

import Mathlib
import Definitions.hex_97.hex_0f.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_ZelevinskyInterleaving_Interleave
import Definitions.hex_56.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShuffleWeightSquareLengthLt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Zc.Comb
open Classical
universe u
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MultiSeg GlobalTheory.CompanionTheory.MultiSeg.Rank
variable {T : Type u}

theorem GlobalTheory.CompanionTheory.MultiSeg.Rank.mem_word {s : T → T} {t y : T} {l : ℕ} : y ∈ word s t l ↔ ∃ i < l, s^[i] t = y := by sorry
