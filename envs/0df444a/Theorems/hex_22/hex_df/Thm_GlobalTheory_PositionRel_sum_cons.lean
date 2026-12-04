-- Prove2me | Theorems.hex_22.hex_df.Thm_GlobalTheory_PositionRel_sum_cons
-- name    : GlobalTheory.PositionRel.sum_cons
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T11:12:48.564176+00:00
-- url     : https://prove2.me/theorems/22df9fa8-1b77-52dd-8454-c4b3b9848428
-- title:
--   Position Rel: sum cons
-- statement:
--   The Position Rel construction uses the sum cons property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiltrationStepFromSectionKernel.lean#L160-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiltrationStepFromSectionKernel.lean#L160-L163

import Mathlib
import Definitions.hex_0d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrActApply
import Definitions.hex_f5.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiltrationStepFromSectionKernel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg GlobalTheory.SteepMult
open GlobalTheory GlobalTheory.PositionRel
variable {R S : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
variable (act : Mat R S →ₗ[ℂ] Module.End ℂ V) (N : Submodule ℂ V)

theorem GlobalTheory.PositionRel.sum_cons {k : ℕ} {β : Type} [AddCommMonoid β] (f : (Fin (k + 1) → NC R S) → β) :
    ∑ g, f g = ∑ x, ∑ g' : Fin k → NC R S, f (Fin.cons x g') := by sorry
