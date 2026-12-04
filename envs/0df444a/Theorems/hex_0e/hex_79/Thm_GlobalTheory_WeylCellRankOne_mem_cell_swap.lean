-- Prove2me | Theorems.hex_0e.hex_79.Thm_GlobalTheory_WeylCellRankOne_mem_cell_swap
-- name    : GlobalTheory.WeylCellRankOne.mem_cell_swap
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:53:13.223942+00:00
-- url     : https://prove2.me/theorems/0e794242-1945-50ec-8fcf-6d3dab0ce657
-- title:
--   Weyl Cell Rank One: mem cell swap
-- statement:
--   The Weyl Cell Rank One construction uses the mem cell swap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemWeylCellUnitaryGroupLongSimpleReflectionIff.lean#L45-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemWeylCellUnitaryGroupLongSimpleReflectionIff.lean#L45-L86

import Mathlib
import Definitions.hex_d8.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvUAbsU
import Definitions.hex_2b.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemWeylCellUnitaryGroupLongSimpleReflectionIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.SatakeBound GlobalTheory.WeylCell Formalism.UG
noncomputable section
open GlobalTheory
open GlobalTheory.WeylCellRankOne
variable {L : Type} [Field L] {n : ℕ}

theorem GlobalTheory.WeylCellRankOne.mem_cell_swap {a b : Fin n} (hab : b.val = a.val + 1) {y : GL (Fin n) L}
    (hy : IsWeylRep (Equiv.swap a b) y) (u : GL (Fin n) L) :
    u ∈ cell y ↔ ∀ i j, ¬ (i = a ∧ j = b) →
      (u : Matrix (Fin n) (Fin n) L) i j = (1 : Matrix (Fin n) (Fin n) L) i j := by sorry
