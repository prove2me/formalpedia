-- Prove2me | Theorems.hex_46.hex_6a.Thm_GlobalTheory_T_towerLevelEmbedding_injective_range_adjoinRoots
-- name    : GlobalTheory.T.towerLevelEmbedding_injective_range_adjoinRoots
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:05:23.391369+00:00
-- url     : https://prove2.me/theorems/466a0de1-3309-4751-94b4-c653ba064022
-- title:
--   T: tower Level Embedding injective range adjoin Roots
-- statement:
--   The T construction uses the tower Level Embedding injective range adjoin Roots property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TowerLevelEmbeddingInjectiveRangeAdjoinRootsStatement.lean#L7-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TowerLevelEmbeddingInjectiveRangeAdjoinRootsStatement.lean#L7-L9

import Mathlib
import Definitions.hex_0c.hex_49.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TowerLevelEmbeddingInjectiveRangeAdjoinRoots
import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
import Definitions.hex_95.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerTowerQqPowLevelEqQ
import Definitions.hex_9b.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TowerLevelEmbeddingInjectiveRangeAdjoinRootsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.K5 GlobalTheory.KumDlog
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.towerLevelEmbedding_injective_range_adjoinRoots : ∀ (p : ℕ) [Fact p.Prime] (Ω : Type) [Field Ω] [Algebra (O0 p) Ω], IsClo p Ω → ∀ (T : Tower p Ω) (m : ℕ), 1 ≤ m → ∀ ι : On p m →ₐ[O0 p] Ω, IsEmb T m ι →
  Function.Injective ι ∧ ι.range = Lev T m := by sorry
