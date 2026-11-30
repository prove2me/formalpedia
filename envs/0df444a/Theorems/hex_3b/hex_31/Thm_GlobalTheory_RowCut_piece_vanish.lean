-- Prove2me | Theorems.hex_3b.hex_31.Thm_GlobalTheory_RowCut_piece_vanish
-- name    : GlobalTheory.RowCut.piece_vanish
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T12:22:11.882132+00:00
-- url     : https://prove2.me/theorems/3b31d530-778f-51b5-a442-05653f05e8f9
-- title:
--   Row Cut: piece vanish
-- statement:
--   The Row Cut construction uses the piece vanish property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilInvariantFunctionalInduction.lean#L102-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilInvariantFunctionalInduction.lean#L102-L110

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

theorem GlobalTheory.RowCut.piece_vanish {Φ : Y × Matrix (Fin (n + 1)) (Fin (m + 1)) k → ℂ}
    (hrow : ∀ y X, X 0 = 0 → Φ (y, X) = 0) (i : Fin (m + 1)) (y : Y)
    (X : Matrix (Fin (n + 1)) (Fin (m + 1)) k) (hX : X 0 i = 0) : piece Φ i (y, X) = 0 := by sorry
