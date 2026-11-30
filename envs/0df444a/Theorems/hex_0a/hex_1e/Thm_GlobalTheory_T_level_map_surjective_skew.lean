-- Prove2me | Theorems.hex_0a.hex_1e.Thm_GlobalTheory_T_level_map_surjective_skew
-- name    : GlobalTheory.T.level_map_surjective_skew
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T13:54:09.80702+00:00
-- url     : https://prove2.me/theorems/0a1e47d4-b636-57d1-9b0c-1235bcb3f51f
-- title:
--   T: level map surjective skew
-- statement:
--   The T construction uses the level map surjective skew property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LevelMapSurjectiveSkewStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LevelMapSurjectiveSkewStatement.lean#L7-L8

import Mathlib
import Definitions.hex_f5.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelMapSurjectiveSkew
import Mathlib
import Definitions.hex_f8.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodRing
import Definitions.hex_7d.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelMapSurjectiveSkewStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.SUCong
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.level_map_surjective_skew : ∀ {A : Type} [CommRing A] {n : Type} [Fintype n] [DecidableEq n] (S : Subring A) (σ : A →+* A) (H : Matrix n n A) (ϖ : A) (q k : ℕ), GoodRing S σ ϖ q → GoodForm S σ H → 1 ≤ k → ∀ Y : Matrix n n (Res S ϖ), Y ∈ skewTr S σ H ϖ → ∃ g ∈ congSU S σ H ϖ k, levMap S ϖ k (g : Matrix n n A) = Y := by sorry
