-- Prove2me | Theorems.hex_42.hex_4d.Thm_GlobalTheory_T_dominanceOrderLE_of_mem_spanWeightVectorsDominatedBy
-- name    : GlobalTheory.T.dominanceOrderLE_of_mem_spanWeightVectorsDominatedBy
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T17:34:51.591606+00:00
-- url     : https://prove2.me/theorems/424df2f7-3514-48d3-b7c0-11daf7563bbc
-- title:
--   T: dominance Order LE of mem span Weight Vectors Dominated By
-- statement:
--   The T construction uses the dominance Order LE of mem span Weight Vectors Dominated By property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DominanceOrderLEOfMemSpanWeightVectorsDominatedBStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DominanceOrderLEOfMemSpanWeightVectorsDominatedBStatement.lean#L7-L8

import Mathlib
import Definitions.hex_ad.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DominanceOrderLEOfMemSpanWeightVectorsDominatedB
import Mathlib
import Definitions.hex_e1.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPolyRep
import Definitions.hex_0b.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DominanceOrderLEOfMemSpanWeightVectorsDominatedBStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.L2.NG ReciprocityTheory.Aut Formalism.AUTREP NumberField GlobalTheory.AlgWtHW
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.dominanceOrderLE_of_mem_spanWeightVectorsDominatedBy : ∀ (n : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] (Φ : GL (Fin n) ℂ → Matrix ι ι ℂ), IsPolyRep Φ → ∀ (μ lam : Fin n → ℤ) (w : ι → ℂ), IsWtVec Φ μ w → w ≠ 0 → w ∈ Sle Φ lam → DomLE μ lam := by sorry
