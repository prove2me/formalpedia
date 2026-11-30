-- Prove2me | solution 1 for Annulus.nPieces_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:24:58.61898+00:00
-- url     : https://prove2.me/submissions/214f5d13-b600-4bbc-aeb3-4bcbbfc2658d

module
public import Definitions.hex_57.hex_18.Def_PlanksLean_Overlap_EqualWidth
public import Definitions.hex_b2.hex_27.Def_PlanksLean_Overlap_Approx
public import Theorems.hex_30.hex_3b.Thm_Annulus_Plank_width_nonneg


set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
namespace Annulus
theorem _root_.solution (Q : Plank) {w : ℝ} (hw : 0 < w) : nPieces Q w * w ≤ Q.width + w := by
  have := Nat.floor_le (div_nonneg Q.width_nonneg hw.le)
  unfold nPieces; push_cast
  rw [le_div_iff₀ hw] at this
  linarith
end Annulus
