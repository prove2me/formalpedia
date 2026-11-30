-- Prove2me | Theorems.hex_13.hex_a9.Thm_GlobalTheory_RowCut_sum_piece
-- name    : GlobalTheory.RowCut.sum_piece
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T12:22:12.592615+00:00
-- url     : https://prove2.me/theorems/13a90924-bda3-5a5e-a17c-1693fe5d5b1a
-- title:
--   Row Cut: sum piece
-- statement:
--   The Row Cut construction uses the sum piece property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilInvariantFunctionalInduction.lean#L112-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilInvariantFunctionalInduction.lean#L112-L115

import Mathlib
import Definitions.hex_7d.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MatrixMeasurableSpace
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_4e.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishAt
import Definitions.hex_c6.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilInvariantFunctionalInduction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Topology Matrix
noncomputable section
open GlobalTheory GlobalTheory.RowCut
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n m : ℕ}
variable {Y : Type} [TopologicalSpace Y]

theorem GlobalTheory.RowCut.sum_piece (Φ : Y × Matrix (Fin (n + 1)) (Fin (m + 1)) k → ℂ) :
    ∑ i, piece Φ i = Φ := by sorry
