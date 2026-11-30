-- Prove2me | solution 1 for Annulus.volume_extra_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:27:00.167891+00:00
-- url     : https://prove2.me/submissions/282419c7-9a43-4dc3-9bb0-20059b29ed2a

module
public import Definitions.hex_57.hex_18.Def_PlanksLean_Overlap_EqualWidth
public import Definitions.hex_b2.hex_27.Def_PlanksLean_Overlap_Approx
public import Theorems.hex_c0.hex_1f.Thm_Annulus_width_lt_nPieces
public import Theorems.hex_d8.hex_63.Thm_Annulus_nPieces_le
public import Theorems.hex_5b.hex_7c.Thm_Annulus_Plank_mem_carrier_iff
public import Theorems.hex_88.hex_83.Thm_Annulus_volume_strip_inter_ball_le


set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
namespace Annulus
theorem _root_.solution (Q : Plank) {w : ℝ} (hw : 0 < w) :
    volume ((enlarged Q w \ Q.carrier) ∩ unitDisk) ≤ ENNReal.ofReal (2 * w) := by
  set k := nPieces Q w
  have hk1 := width_lt_nPieces Q hw
  have hk2 := nPieces_le Q hw
  set t := (k * w - Q.width) / 4
  have hsub : (enlarged Q w \ Q.carrier) ∩ unitDisk ⊆
      ({x | |inner ℝ x Q.n - (Q.mid + Q.width / 2 + t)| ≤ t} ∩ closedBall 0 1) ∪
      ({x | |inner ℝ x Q.n - (Q.mid - Q.width / 2 - t)| ≤ t} ∩ closedBall 0 1) := by
    rintro x ⟨⟨hx1, hx2⟩, hx3⟩
    simp only [enlarged, mem_setOf_eq, abs_le] at hx1
    rw [Q.mem_carrier_iff, abs_le, not_and_or] at hx2
    simp only [mem_union, mem_inter_iff, mem_setOf_eq, abs_le]
    rcases hx2 with h | h
    · right; refine ⟨⟨?_, ?_⟩, hx3⟩ <;> simp only [t] <;> linarith
    · left; refine ⟨⟨?_, ?_⟩, hx3⟩ <;> simp only [t] <;> linarith
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  refine (add_le_add (volume_strip_inter_ball_le Q.norm_n _ t 0 1)
    (volume_strip_inter_ball_le Q.norm_n _ t 0 1)).trans ?_
  rw [← ENNReal.ofReal_add (by simp only [t]; linarith) (by simp only [t]; linarith)]
  apply ENNReal.ofReal_le_ofReal
  simp only [t]; linarith
end Annulus
