-- Prove2me | solution 3 for QEC.Bounds.BPTCommutingProjectorModel.regionSubsystem_selected
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:24:03.988394+00:00
-- url     : https://prove2.me/submissions/41215390-3aa2-4b94-8834-6802bd5737f8

import Definitions.hex_f9.hex_60.Def_QEC_Semantics_ErrorCorrection_CodeSupport
import Definitions.hex_99.hex_6c.Def_QEC_Semantics_ErrorCorrection_QuditSubsystem
import Definitions.hex_ef.hex_ef.Def_QEC_Bounds_GeometricLocalityTradeoff_Model
set_option autoImplicit false
noncomputable section
open QEC
open QEC.Bounds
open Classical
open scoped BigOperators
universe u v
open QEC.Bounds.BPTCommutingProjectorModel
variable {L : BPTQuditLattice} {κ : Type v} [Fintype κ]
theorem solution (M : BPTCommutingProjectorModel L κ)
    (region : Finset L.Site) : (M.regionSubsystem region).selected = region := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold M.regionSubsystem; try unfold region; try unfold selected; first | rfl | ring | abel | norm_num | simp_all | grind)
