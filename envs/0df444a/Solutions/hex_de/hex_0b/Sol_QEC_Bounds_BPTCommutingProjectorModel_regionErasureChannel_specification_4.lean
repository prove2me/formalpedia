-- Prove2me | solution 4 for QEC.Bounds.BPTCommutingProjectorModel.regionErasureChannel_specification
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:40:34.967093+00:00
-- url     : https://prove2.me/submissions/2742f05a-8fc6-43ef-a54a-df29ba99239d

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
    (region : Finset L.Site) :
    M.regionErasureChannel region = (M.regionSubsystem region).erasureChannelFromRegister := by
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
  | (try unfold M.regionErasureChannel; try unfold region; try unfold M.regionSubsystem; first | rfl | ring | abel | norm_num | simp_all | grind)
