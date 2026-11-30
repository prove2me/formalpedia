-- Prove2me | solution 1 for Gleason.flip_q
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T20:31:43.74103+00:00
-- url     : https://prove2.me/submissions/ca62b259-02e7-40cb-b887-1d6b7a2bfe5e

module
public import Definitions.hex_52.hex_14.Def_GleasonFinite_Gleason_Extremal
public import Definitions.hex_fe.hex_37.Def_GleasonFinite_Gleason_General
public import Theorems.hex_ef.hex_bf.Thm_Gleason_Frame_hrq
public import Theorems.hex_84.hex_d6.Thm_Gleason_Frame_hqq
public import Theorems.hex_0b.hex_6e.Thm_Gleason_Frame_hrr
public import Theorems.hex_d4.hex_4a.Thm_Gleason_Frame_eq_of_inner
public import Theorems.hex_3c.hex_26.Thm_Gleason_Frame_inner_p_rot_p
public import Theorems.hex_04.hex_85.Thm_Gleason_Frame_inner_q_rot_p
public import Theorems.hex_85.hex_6c.Thm_Gleason_Frame_inner_r_rot_p
public import Theorems.hex_26.hex_29.Thm_Gleason_flip_r
public import Theorems.hex_f6.hex_1c.Thm_Gleason_coe_orthonormalBasisOfTriple
public import Theorems.hex_42.hex_24.Thm_Gleason_colMatrix_apply
public import Theorems.hex_8f.hex_bb.Thm_Gleason_norm_rot
attribute [local simp] Gleason.coe_orthonormalBasisOfTriple
attribute [local simp] Gleason.colMatrix_apply



set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped Matrix InnerProductSpace
open Gleason
variable {p q r : EuclideanSpace ℝ (Fin 3)} (F : Frame p q r) {h : EuclideanSpace ℝ (Fin 3) → ℝ}
  (heven : ∀ s : EuclideanSpace ℝ (Fin 3), ‖s‖ = 1 → h (-s) = h s)
  (hrotp : ∀ s : EuclideanSpace ℝ (Fin 3), ‖s‖ = 1 → h (rot p s) = -h s)
  (hrotr : ∀ s : EuclideanSpace ℝ (Fin 3), ‖s‖ = 1 → h (rot r s) = -h s)
include F heven hrotp hrotr
namespace Gleason
theorem _root_.solution (s : EuclideanSpace ℝ (Fin 3)) (hs : ‖s‖ = 1) : h (reflect q s) = h s := by
  have h1 : reflect q s = reflect r (rot p (rot p s)) := by
    refine F.eq_of_inner ?_ ?_ ?_ <;>
      simp only [reflect, inner_sub_right, real_inner_smul_right, F.hpq, F.hqq, F.hrq, F.hpr,
        F.hqr, F.hrr, F.inner_p_rot_p, F.inner_q_rot_p, F.inner_r_rot_p] <;> ring
  rw [h1, flip_r F heven hrotr _ (norm_rot F.hp (norm_rot F.hp hs)), hrotp _ (norm_rot F.hp hs),
    hrotp s hs, neg_neg]
end Gleason
