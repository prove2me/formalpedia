-- Prove2me | solution 1 for Gleason.isFrameFunction_quadFrame
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:59:35.350369+00:00
-- url     : https://prove2.me/submissions/2bc95807-e0b8-48e8-9ec3-cc43f88b6f67

module
public import Definitions.hex_52.hex_14.Def_GleasonFinite_Gleason_Extremal
public import Definitions.hex_fe.hex_37.Def_GleasonFinite_Gleason_General
public import Theorems.hex_6a.hex_59.Thm_Gleason_Frame_hq1
public import Theorems.hex_7b.hex_90.Thm_Gleason_IsFrameFunction_add
public import Theorems.hex_42.hex_f7.Thm_Gleason_IsFrameFunction_smul
public import Theorems.hex_f6.hex_1c.Thm_Gleason_coe_orthonormalBasisOfTriple
public import Theorems.hex_42.hex_24.Thm_Gleason_colMatrix_apply
public import Theorems.hex_fa.hex_31.Thm_Gleason_isFrameFunction_inner_sq
attribute [local simp] Gleason.coe_orthonormalBasisOfTriple
attribute [local simp] Gleason.colMatrix_apply



set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped Matrix InnerProductSpace
open Gleason
variable {p q r : EuclideanSpace ℝ (Fin 3)} (F : Frame p q r) {M α m W : ℝ}
include F
namespace Gleason
theorem _root_.solution : IsFrameFunction ℝ (quadFrame M α m p q r) (M + α + m) := by
  have h1 := (isFrameFunction_inner_sq F.hp).smul M
  have h2 := (isFrameFunction_inner_sq F.hq1).smul α
  have h3 := (isFrameFunction_inner_sq F.hr).smul m
  have := (h1.add h2).add h3
  simp only [mul_one] at this
  exact this
end Gleason
