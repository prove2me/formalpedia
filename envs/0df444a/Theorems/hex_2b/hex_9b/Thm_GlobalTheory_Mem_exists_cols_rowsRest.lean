-- Prove2me | Theorems.hex_2b.hex_9b.Thm_GlobalTheory_Mem_exists_cols_rowsRest
-- name    : GlobalTheory.Mem.exists_cols_rowsRest
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T00:51:07.523129+00:00
-- url     : https://prove2.me/theorems/2b9b4a16-ba70-572a-9960-e3d7242d2739
-- title:
--   Mem: exists cols rows Rest
-- statement:
--   The Mem construction uses the exists cols rows Rest property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsColsRowsRestPos.lean#L212-L238
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsColsRowsRestPos.lean#L212-L238

import Mathlib
import Definitions.hex_89.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RowsRestWordColumnUnitBaseTuple
import Definitions.hex_77.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsPotential
import Definitions.hex_e2.hex_44.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsColsRowsRestPos
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem
open Formalism.BasicNotions RowsModel

theorem GlobalTheory.Mem.exists_cols_rowsRest (B : Base) (D : ℕ) :
    ∃ (C : Cols B) (W : RowsRest B C), W.Drows = D ∧ W.D0 = D ∧ (∀ u, Nontrivial (W.Mu u)) ∧
      (∀ μ, Module.finrank ℂ (W.Amb μ) = 1) ∧ (∀ μ, W.eOp μ = LinearMap.id) ∧
      ∀ μ j, Module.finrank ℂ (W.Mt μ j) = D := by sorry
