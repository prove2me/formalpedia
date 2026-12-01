-- Prove2me | solution 1 for Panoptic.card_inter_gt_of_iou
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T06:06:41.500059+00:00
-- url     : https://prove2.me/submissions/ed09073a-9ab8-46c4-8454-fe9982753859

import Definitions.hex_43.hex_4f.Def_PanopticDuplicados
import Definitions.hex_6c.hex_c1.Def_PanopticTecho

set_option autoImplicit true
open Panoptic
open Finset
variable {α : Type*} [DecidableEq α]
namespace Panoptic
theorem _root_.solution (P A : Finset α) (h : (1 : ℝ) / 2 < iou P A) :
    (P.card : ℝ) < 2 * ((P ∩ A).card : ℝ) := by
  unfold iou at h
  have hu : (0 : ℝ) < ((P ∪ A).card : ℝ) := by
    rcases Nat.eq_zero_or_pos (P ∪ A).card with h0 | hpos
    · rw [h0] at h; norm_num at h
    · exact_mod_cast hpos
  have hle : (P.card : ℝ) ≤ ((P ∪ A).card : ℝ) := by
    exact_mod_cast card_le_card subset_union_left
  rw [div_lt_div_iff₀ (by norm_num : (0:ℝ) < 2) hu] at h
  linarith
end Panoptic
