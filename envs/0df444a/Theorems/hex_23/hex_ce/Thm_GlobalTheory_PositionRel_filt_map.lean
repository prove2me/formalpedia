-- Prove2me | Theorems.hex_23.hex_ce.Thm_GlobalTheory_PositionRel_filt_map
-- name    : GlobalTheory.PositionRel.filt_map
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T11:12:36.780093+00:00
-- url     : https://prove2.me/theorems/23ce64b3-d9c6-5748-83a6-455e9b10122f
-- title:
--   Position Rel: filt map
-- statement:
--   The Position Rel construction uses the filt map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiltrationStepFromSectionKernel.lean#L82-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiltrationStepFromSectionKernel.lean#L82-L91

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

theorem GlobalTheory.PositionRel.filt_map {m m' : ℕ} (T : V →ₗ[ℂ] V)
    (hT : ∀ j ≤ m, ∀ (h : Fin j → NC R S) (n : N), T (word act h n) ∈ filt act N m') :
    ∀ v ∈ filt act N m, T v ∈ filt act N m' := by sorry
