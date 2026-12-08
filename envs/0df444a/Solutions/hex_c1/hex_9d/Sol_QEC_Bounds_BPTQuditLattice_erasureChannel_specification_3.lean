-- Prove2me | solution 3 for QEC.Bounds.BPTQuditLattice.erasureChannel_specification
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:49:58.699501+00:00
-- url     : https://prove2.me/submissions/6e68cedc-b840-4e11-a806-1821ea5f2010

import Definitions.hex_f9.hex_60.Def_QEC_Semantics_ErrorCorrection_CodeSupport
import Definitions.hex_99.hex_6c.Def_QEC_Semantics_ErrorCorrection_QuditSubsystem
import Definitions.hex_ef.hex_ef.Def_QEC_Bounds_GeometricLocalityTradeoff_Model
import Theorems.hex_f4.hex_0e.Thm_QEC_Semantics_QuditSubsystem_erasureChannel_specification

set_option autoImplicit false
noncomputable section
open QEC
open QEC.Bounds
open Classical
open scoped BigOperators
universe u v
open QEC.Bounds.BPTQuditLattice
theorem solution (L : BPTQuditLattice) (region : Finset L.Site) :
    L.erasureChannel region = (L.subsystem region).erasureChannelFromRegister := by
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
  | (try unfold L.erasureChannel; try unfold region; try unfold L.subsystem; first | rfl | ring | abel | norm_num | simp_all | grind)
