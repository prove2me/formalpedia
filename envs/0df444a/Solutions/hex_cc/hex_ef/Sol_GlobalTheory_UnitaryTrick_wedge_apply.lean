-- Prove2me | solution 1 for GlobalTheory.UnitaryTrick.wedge_apply
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:18:51.082185+00:00
-- url     : https://prove2.me/submissions/5bc69be0-a7b8-41cc-8c40-46481480994a

import Mathlib
import Definitions.hex_0d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrActApply
import Definitions.hex_ab.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HighestWeightModuleUnitaryForm
import Theorems.hex_fc.hex_45.Thm_GlobalTheory_UnitaryTrick_kronFam_one
import Theorems.hex_90.hex_85.Thm_GlobalTheory_UnitaryTrick_kronFam_wedge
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
theorem solution (ι : K → I) (g : K → I) :
    wedge ι g = det (of fun l j => (1 : Matrix I I ℂ) (g j) (ι l)) := by
  simpa [kronFam_one] using kronFam_wedge ι 1 g
