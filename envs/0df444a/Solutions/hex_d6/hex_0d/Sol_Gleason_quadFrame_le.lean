-- Prove2me | solution 1 for Gleason.quadFrame_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:00:22.946669+00:00
-- url     : https://prove2.me/submissions/d514118e-253e-47ec-abfc-1e8d95efa4d7

module
public import Definitions.hex_52.hex_14.Def_GleasonFinite_Gleason_Extremal
public import Definitions.hex_fe.hex_37.Def_GleasonFinite_Gleason_General
public import Theorems.hex_84.hex_f8.Thm_Gleason_Frame_sum_sq

set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped Matrix InnerProductSpace
open Gleason
variable {p q r : EuclideanSpace ℝ (Fin 3)} (F : Frame p q r) {M α m W : ℝ}
include F
namespace Gleason
theorem _root_.solution (hM : M ≤ W) (hα : α ≤ W) (hm : m ≤ W) (s : EuclideanSpace ℝ (Fin 3))
    (hs : ‖s‖ = 1) : quadFrame M α m p q r s ≤ W := by
  have h := F.sum_sq s
  rw [hs, one_pow] at h
  have hW1 : W * (⟪p, s⟫_ℝ ^ 2 + ⟪q, s⟫_ℝ ^ 2 + ⟪r, s⟫_ℝ ^ 2) = W := by rw [h, mul_one]
  have h1 := mul_le_mul_of_nonneg_right hM (sq_nonneg ⟪p, s⟫_ℝ)
  have h2 := mul_le_mul_of_nonneg_right hα (sq_nonneg ⟪q, s⟫_ℝ)
  have h3 := mul_le_mul_of_nonneg_right hm (sq_nonneg ⟪r, s⟫_ℝ)
  unfold quadFrame
  linarith
end Gleason
