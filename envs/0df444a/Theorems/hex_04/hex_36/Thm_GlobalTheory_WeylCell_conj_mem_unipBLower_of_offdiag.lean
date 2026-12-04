-- Prove2me | Theorems.hex_04.hex_36.Thm_GlobalTheory_WeylCell_conj_mem_unipBLower_of_offdiag
-- name    : GlobalTheory.WeylCell.conj_mem_unipBLower_of_offdiag
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:53:27.236984+00:00
-- url     : https://prove2.me/theorems/0436b7ce-34f0-51dd-b210-cfdad34b7dda
-- title:
--   Weyl Cell: conj mem unip BLower of offdiag
-- statement:
--   The Weyl Cell construction uses the conj mem unip BLower of offdiag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorusConjugationWeylCell.lean#L65-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorusConjugationWeylCell.lean#L65-L71

import Mathlib
import Definitions.hex_d8.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvUAbsU
import Definitions.hex_62.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusConjugationWeylCell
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
open GlobalTheory.WeylCell
variable {L : Type} [Field L] {n : ℕ}

theorem GlobalTheory.WeylCell.conj_mem_unipBLower_of_offdiag {D : GL (Fin n) L}
    (hD : ∀ i j, i ≠ j → (D : Matrix (Fin n) (Fin n) L) i j = 0) {g : GL (Fin n) L}
    (hg : g ∈ unipBLower L (Fin n)) : D⁻¹ * g * D ∈ unipBLower L (Fin n) := by sorry
