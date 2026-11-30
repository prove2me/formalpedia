-- Prove2me | Theorems.hex_1a.hex_e8.Thm_GlobalTheory_LoopV_Cell_mono_mul_inv
-- name    : GlobalTheory.LoopV.Cell.mono_mul_inv
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T13:54:44.821425+00:00
-- url     : https://prove2.me/theorems/1ae87931-ab0a-53d1-b7f0-122dfcf6ac65
-- title:
--   Cell: mono mul inv
-- statement:
--   The Cell construction uses the mono mul inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GramUnipotentStabilizerBruhatCellConjRoot.lean#L76-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GramUnipotentStabilizerBruhatCellConjRoot.lean#L76-L85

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
variable {w : Matrix (Fin N) (Fin N) K} {σ : Equiv.Perm (Fin N)} {d : Fin N → K}

theorem GlobalTheory.LoopV.Cell.mono_mul_inv (hd : ∀ i, d i ≠ 0) (hw : ∀ i j, w i j = if j = σ i then d i else 0) :
    w * (Matrix.of fun k j => if k = σ j then (d j)⁻¹ else 0) = 1 := by sorry
