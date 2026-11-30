-- Prove2me | solution 1 for Gleason.Frame.inner_p_rot_r
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T19:00:27.463179+00:00
-- url     : https://prove2.me/submissions/01e795f1-146e-4e12-85d8-21abbf01016a

module
public import Definitions.hex_52.hex_14.Def_GleasonFinite_Gleason_Extremal
public import Definitions.hex_fe.hex_37.Def_GleasonFinite_Gleason_General
public import Theorems.hex_cc.hex_7c.Thm_Gleason_inner_cross_perm
public import Theorems.hex_9c.hex_35.Thm_Gleason_Frame_cross_p_r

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
theorem _root_.solution (s : EuclideanSpace ℝ (Fin 3)) : ⟪p, rot r s⟫_ℝ = -⟪q, s⟫_ℝ := by
  rw [rot, inner_add_right, real_inner_smul_right, F.hpr, inner_cross_perm, F.cross_p_r,
    inner_neg_right, real_inner_comm q s]; ring
end Gleason.Frame
