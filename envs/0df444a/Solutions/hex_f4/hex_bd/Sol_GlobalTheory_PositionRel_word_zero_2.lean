-- Prove2me | solution 2 for GlobalTheory.PositionRel.word_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T10:39:54.79963+00:00
-- url     : https://prove2.me/submissions/0fcb2366-572e-49dd-9efc-32309d3def50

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
theorem solution (h : Fin 0 → NC R S) : word act h = 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
