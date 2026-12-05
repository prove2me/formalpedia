-- Prove2me | solution 1 for GlobalTheory.UnitaryTrick.position_conjTranspose
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:02:22.137486+00:00
-- url     : https://prove2.me/submissions/48c423a5-c2e1-42a4-9dc6-3dc812452ca0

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
theorem solution (i : K) (Z : Matrix I I ℂ) : (intersection_update_fsHerm_neg_one i Z)ᴴ = intersection_update_fsHerm_neg_one i Zᴴ := by
  ext g h
  simp only [intersection_update_fsHerm_neg_one, LinearMap.coe_mk, AddHom.coe_mk, of_apply, conjTranspose_apply, star_mul', star_prod]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  simp [one_apply, eq_comm]
