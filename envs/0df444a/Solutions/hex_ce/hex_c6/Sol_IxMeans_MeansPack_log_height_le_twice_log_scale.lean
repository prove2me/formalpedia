-- Prove2me | solution 1 for IxMeans.MeansPack.log_height_le_twice_log_scale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:46:22.593463+00:00
-- url     : https://prove2.me/submissions/dd7b1bf0-eee7-4282-95c7-1e375f45f966

import Definitions.hex_a6.hex_f4.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LeafBounds_LeafMeans_LeafMeansFree
import Definitions.hex_5e.hex_f0.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LeafBounds_PackedMeans_IndexMeans_MeansPf
import Theorems.hex_d0.hex_cc.Thm_IxMeans_MeansPack_log_scale_lower_bounds
import Theorems.hex_a8.hex_88.Thm_IxMeans_MeansPack_B0_pos_and_le_two_mul_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open IxMeans
open IxMeans.MeansPack
variable {Tau ι : Type} [Fintype Tau] [Fintype ι] (P : MeansPack Tau ι)
namespace IxMeans.MeansPack
theorem _root_.solution (h : Rows P) (hd : P.HeightGapBound) : Real.log (P.B0 * P.rd) + |P.Lp| ≤ 2 * P.LL0 := by
  obtain ⟨hB0, hB2⟩ := P.B0_pos_and_le_two_mul_b h hd
  obtain ⟨_, _, hlx, hbr0⟩ := P.log_scale_lower_bounds h
  have hrd := h.hrd
  have hb := h.hb
  have h1 : Real.log (P.B0 * P.rd) ≤ Real.log (2 * P.b * P.rd) :=
    Real.log_le_log (mul_pos hB0 (by linarith)) (mul_le_mul_of_nonneg_right hB2 (by linarith))
  have h2 : Real.log (2 * P.b * P.rd) = Real.log 2 + Real.log (P.b * P.rd) := by
    rw [mul_assoc, Real.log_mul (by norm_num) (mul_pos hb (by linarith)).ne']
  have h3 := Real.log_two_lt_d9
  have h4 : Real.log (P.b * P.rd) ≤ Real.log (P.b * P.rd) * Real.log (Real.log P.x) := by
    nlinarith [h.hllx]
  have hab := abs_nonneg P.Lp
  unfold LL0
  linarith
end IxMeans.MeansPack
