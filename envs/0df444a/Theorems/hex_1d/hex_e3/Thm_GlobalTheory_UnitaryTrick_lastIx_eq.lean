-- Prove2me | Theorems.hex_1d.hex_e3.Thm_GlobalTheory_UnitaryTrick_lastIx_eq
-- name    : GlobalTheory.UnitaryTrick.lastIx_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:48:53.096639+00:00
-- url     : https://prove2.me/theorems/1de3c6a8-7be0-51ab-b62b-5847c457223c
-- title:
--   Unitary Trick: last Ix eq
-- statement:
--   The Unitary Trick construction uses the last Ix eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HighestWeightModuleUnitaryForm.lean#L239-L240
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HighestWeightModuleUnitaryForm.lean#L239-L240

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

theorem GlobalTheory.UnitaryTrick.lastIx_eq {a b : Ix R S} (h : sameBlock a b) : lastIx a = lastIx b := by sorry
