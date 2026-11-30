-- Prove2me | solution 1 for Gleason.Frame.cross_q_p
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:58:59.078839+00:00
-- url     : https://prove2.me/submissions/6523b81d-5e21-4f9d-abd9-6ef127fea098

module
public import Definitions.hex_52.hex_14.Def_GleasonFinite_Gleason_Extremal
public import Definitions.hex_fe.hex_37.Def_GleasonFinite_Gleason_General
public import Theorems.hex_fa.hex_46.Thm_Gleason_cross_cross_left
public import Theorems.hex_82.hex_6f.Thm_Gleason_Frame_hrp
public import Theorems.hex_f6.hex_1c.Thm_Gleason_coe_orthonormalBasisOfTriple
public import Theorems.hex_42.hex_24.Thm_Gleason_colMatrix_apply
attribute [local simp] Gleason.coe_orthonormalBasisOfTriple
attribute [local simp] Gleason.colMatrix_apply



set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped Matrix InnerProductSpace
open Gleason
open Gleason.Frame
variable {p q r : EuclideanSpace ℝ (Fin 3)} (F : Frame p q r)
include F
namespace Gleason.Frame
theorem _root_.solution : cross q p = -r := by
  rw [F.hq, cross_cross_left, F.hrp, real_inner_self_eq_norm_sq, F.hp]
  simp
end Gleason.Frame
