-- Prove2me | solution 1 for GlobalTheory.UnitaryTrick.kronFam_one
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:06:35.667438+00:00
-- url     : https://prove2.me/submissions/33a42701-75ad-4c17-bbe1-998eed751737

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
variable {K I : Type} [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I]
theorem solution : kronFam (1 : K → Matrix I I ℂ) = 1 := by
  ext g h
  simp [kronFam, one_apply, Finset.prod_boole, funext_iff]
