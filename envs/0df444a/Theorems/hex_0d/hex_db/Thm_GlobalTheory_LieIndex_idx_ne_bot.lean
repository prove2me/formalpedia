-- Prove2me | Theorems.hex_0d.hex_db.Thm_GlobalTheory_LieIndex_idx_ne_bot
-- name    : GlobalTheory.LieIndex.idx_ne_bot
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T17:05:59.955657+00:00
-- url     : https://prove2.me/theorems/0ddbd989-6b56-5999-8080-a7474cf26faf
-- title:
--   Lie Index: idx ne bot
-- statement:
--   The Lie Index construction uses the idx ne bot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MultilinearMemSpan.lean#L114-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MultilinearMemSpan.lean#L114-L138

import Mathlib
import Definitions.hex_41.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointShiftSt
import Definitions.hex_c8.hex_82.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicEmbeddingValuationNorm
import Definitions.hex_24.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultilinearMemSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.FlatCM
open GlobalTheory GlobalTheory.LieIndex
variable {K V : Type} [Field K] [NumberField K] [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]

theorem GlobalTheory.LieIndex.idx_ne_bot (m : ℕ) {L N : Submodule (𝓞 K) V} (hL : L.FG) (h : (L : Set V) ⊆ Submodule.span K (N : Set V)) :
    idx K m L N ≠ ⊥ := by sorry
