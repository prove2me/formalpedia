-- Prove2me | Theorems.hex_0b.hex_00.Thm_GlobalTheory_UnitaryTrick_lastIx_pos
-- name    : GlobalTheory.UnitaryTrick.lastIx_pos
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:49:39.112453+00:00
-- url     : https://prove2.me/theorems/0b0033cc-8c2d-53af-979a-8dba6d3909f3
-- title:
--   Unitary Trick: last Ix pos
-- statement:
--   The Unitary Trick construction uses the last Ix pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HighestWeightModuleUnitaryForm.lean#L242-L244
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HighestWeightModuleUnitaryForm.lean#L242-L244

import Mathlib
import Definitions.hex_0d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrActApply
import Definitions.hex_ab.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HighestWeightModuleUnitaryForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg GlobalTheory.SteepMult GlobalTheory.TensorHW GlobalTheory.BlockReps
open Matrix
open scoped Kronecker
open GlobalTheory GlobalTheory.UnitaryTrick
variable {R S : ℕ}

theorem GlobalTheory.UnitaryTrick.lastIx_pos (a : Ix R S) : a = lastIx a ∨ posC a (lastIx a) := by sorry
