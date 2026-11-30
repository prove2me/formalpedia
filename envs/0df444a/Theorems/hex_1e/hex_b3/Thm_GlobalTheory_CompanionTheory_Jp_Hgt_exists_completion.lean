-- Prove2me | Theorems.hex_1e.hex_b3.Thm_GlobalTheory_CompanionTheory_Jp_Hgt_exists_completion
-- name    : GlobalTheory.CompanionTheory.Jp.Hgt.exists_completion
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T14:53:28.481271+00:00
-- url     : https://prove2.me/theorems/1eb32b0f-3d21-5123-8202-2855229a89b5
-- title:
--   Hgt: exists completion
-- statement:
--   The Hgt construction uses the exists completion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HeightBoundStatement.lean#L71-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HeightBoundStatement.lean#L71-L98

import Mathlib
import Definitions.hex_db.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JpUnif
import Definitions.hex_b0.hex_66.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeightBoundStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped NNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Jp GlobalTheory.CompanionTheory.Jp.Hgt
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.Jp.Hgt.exists_completion {k : Type} [Field k] (v : Fin n → Ix n → k) (hv : LinearIndependent k v) :
    ∃ G : GL (Ix n) k, ∀ j c, G.1 (Sum.inr j) c = v j c := by sorry
