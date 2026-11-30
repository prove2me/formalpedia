-- Prove2me | Theorems.hex_0e.hex_e7.Thm_GlobalTheory_RowCut_isTop_sel
-- name    : GlobalTheory.RowCut.isTop_sel
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T12:22:11.709026+00:00
-- url     : https://prove2.me/theorems/0ee7cad5-dd10-5a73-a2b8-34ac2292d978
-- title:
--   Row Cut: is Top sel
-- statement:
--   The Row Cut construction uses the is Top sel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilInvariantFunctionalInduction.lean#L23-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilInvariantFunctionalInduction.lean#L23-L24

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

theorem GlobalTheory.RowCut.isTop_sel (X : Matrix (Fin (n + 1)) (Fin (m + 1)) k) : IsTop X (sel X) := by sorry
