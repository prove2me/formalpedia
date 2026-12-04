-- Prove2me | Theorems.hex_27.hex_5d.Thm_GlobalTheory_CasimirBound_unitK_adj
-- name    : GlobalTheory.CasimirBound.unitK_adj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T00:11:05.030755+00:00
-- url     : https://prove2.me/theorems/275ddbbf-77f2-53f1-9ae4-dc13da7c2b54
-- title:
--   Casimir Bound: unit K adj
-- statement:
--   The Casimir Bound construction uses the unit K adj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CasimirLowerBoundOnStableSubspace.lean#L13-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CasimirLowerBoundOnStableSubspace.lean#L13-L20

import Mathlib
import Definitions.hex_0d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrActApply
import Definitions.hex_af.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CasimirLowerBoundOnStableSubspace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg GlobalTheory.SteepMult GlobalTheory.TensorHW GlobalTheory.BlockReps
noncomputable section
open GlobalTheory GlobalTheory.CasimirBound
variable {R S : ℕ} {W : Type} [AddCommGroup W] [Module ℂ W]
  {actW : Mat R S →ₗ[ℂ] Module.End ℂ W} {B : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ}

theorem GlobalTheory.CasimirBound.unitK_adj (hB : IsUnitary actW B) (a b : Ix R S) (x y : W) :
    B (unitK actW a b x) y = B x (unitK actW b a y) := by sorry
