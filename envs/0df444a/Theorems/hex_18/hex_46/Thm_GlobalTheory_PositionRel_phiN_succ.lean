-- Prove2me | Theorems.hex_18.hex_46.Thm_GlobalTheory_PositionRel_phiN_succ
-- name    : GlobalTheory.PositionRel.phiN_succ
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T06:39:10.020896+00:00
-- url     : https://prove2.me/theorems/18468021-237f-5334-ae94-43f97cf40a6f
-- title:
--   Position Rel: phi N succ
-- statement:
--   The Position Rel construction uses the phi N succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiltrationStepFromSectionKernel.lean#L165-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiltrationStepFromSectionKernel.lean#L165-L171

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

theorem GlobalTheory.PositionRel.phiN_succ (k : ℕ) (Ψ : (Fin (k + 1) → NC R S) → N) :
    phiN act N (k + 1) Ψ = ∑ x, act (eNC x) (phiN act N k (fun g' => Ψ (Fin.cons x g'))) := by sorry
