-- Prove2me | Theorems.hex_39.hex_4b.Thm_GlobalTheory_dense_rat_symplecticGroup_fin
-- name    : GlobalTheory.dense_rat_symplecticGroup_fin
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:44:20.640969+00:00
-- url     : https://prove2.me/theorems/394be96c-7fc6-49a6-bd30-b0754e156ee5
-- title:
--   Global Theory: dense rat symplectic Group fin
-- statement:
--   The Global Theory construction uses the dense rat symplectic Group fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRatDetNeZeroOfSymplectic.lean#L274-L276
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRatDetNeZeroOfSymplectic.lean#L274-L276

import Mathlib
import Definitions.hex_62.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRatDetNeZeroOfSymplectic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory

theorem GlobalTheory.dense_rat_symplecticGroup_fin : ∀ g : ℕ, Dense {γ : Matrix.symplecticGroup (Fin g) ℝ |
    ∀ i j, ∃ q : ℚ, (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ) i j = q} := by sorry
