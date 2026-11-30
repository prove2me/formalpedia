-- Prove2me | Theorems.hex_2f.hex_3f.Thm_GlobalTheory_LoopV_Cell_mem_lieU_cell
-- name    : GlobalTheory.LoopV.Cell.mem_lieU_cell
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T00:40:00.957275+00:00
-- url     : https://prove2.me/theorems/2f3f4ad6-2585-56e0-88d1-cbda250a1ca7
-- title:
--   Cell: mem lie U cell
-- statement:
--   The Cell construction uses the mem lie U cell property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GramUnipotentStabilizerBruhatCellConjRoot.lean#L262-L271
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GramUnipotentStabilizerBruhatCellConjRoot.lean#L262-L271

import Mathlib
import Definitions.hex_cb.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OfRoots
import Definitions.hex_a2.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GramUnipotentStabilizerBruhatCellConjRoot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Matrix Formalism.MainNotions.S GlobalTheory.LoopV
open scoped ENNReal Classical
open GlobalTheory GlobalTheory.LoopV GlobalTheory.LoopV.Cell
variable {K : Type} [Field K] {N : ℕ}

theorem GlobalTheory.LoopV.Cell.mem_lieU_cell {L U w : Matrix (Fin N) (Fin N) K} (hL : IsLoUni L) (hU : IsUpUni U)
    (hw : IsUnit w.det) (x : Matrix (Fin N) (Fin N) K) :
    x ∈ lieU (L * w * U) ↔ U * x * U⁻¹ ∈ lieU w := by sorry
