-- Prove2me | solution 1 for IxMeans.MeansPack.means_a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:54:34.03655+00:00
-- url     : https://prove2.me/submissions/205f11b0-599d-4240-82ea-208b33aa3274

import Definitions.hex_a6.hex_f4.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LeafBounds_LeafMeans_LeafMeansFree
import Definitions.hex_5e.hex_f0.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LeafBounds_PackedMeans_IndexMeans_MeansPf
import Theorems.hex_0a.hex_f7.Thm_IxMeans_MeansPack_nrm_nonneg
import Theorems.hex_d0.hex_cc.Thm_IxMeans_MeansPack_log_scale_lower_bounds
import Theorems.hex_a6.hex_92.Thm_IxMeans_MeansPack_cc_eq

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
theorem _root_.solution (h : Rows P) (ha : P.IntermediateScaleBounds) (h6 : P.I6) (hp : P.PrimeSum) :
    (P.T : ℝ) * P.cc ≤ (Ce + 105) * P.LL0 * (P.U + P.E0) + P.T * P.Qcc := by
  obtain ⟨hLL, hLL1, _, _⟩ := P.log_scale_lower_bounds h
  have hL := h.hL
  have hT : (0 : ℝ) ≤ P.T := Nat.cast_nonneg _
  have hD : (0 : ℝ) ≤ P.D := Nat.cast_nonneg _
  have hU1 : 0 ≤ P.U1 := P.nrm_nonneg _
  have hUp : 0 ≤ P.Up := P.nrm_nonneg _
  have hPa : 0 ≤ P.Pa := by unfold Pa Cn; positivity
  obtain ⟨ha1, ha2⟩ := ha
  have hDU : 0 ≤ ((P.D : ℝ) + 1) * P.U1 := mul_nonneg (by linarith) hU1
  have tU1 : (P.T : ℝ) * P.U1 ≤ P.U + P.E0 := by nlinarith
  have tUp : (P.T : ℝ) * P.Up ≤ P.U + P.E0 := by nlinarith [mul_le_mul_of_nonneg_left ha2 hT]
  have hA : 0 ≤ P.U + P.E0 := by nlinarith [mul_nonneg hT hU1]
  rw [P.cc_eq]
  unfold I6 at h6
  unfold PrimeSum at hp
  have hCe : (0 : ℝ) ≤ Ce * P.LL0 := by unfold Ce; linarith
  have k1 := mul_le_mul_of_nonneg_left h6 hT
  have k2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp (by linarith : 0 ≤ P.Up + P.Pa)) hT
  have k3 : Ce * P.LL0 * (P.T * P.U1) ≤ Ce * P.LL0 * (P.U + P.E0) := mul_le_mul_of_nonneg_left tU1 hCe
  have k4 : 104 * P.L * (P.T * P.Up) ≤ 104 * P.L * (P.U + P.E0) := mul_le_mul_of_nonneg_left tUp (by linarith)
  have k5 : (104 * P.L + 1 / 2) * (P.U + P.E0) ≤ 105 * P.LL0 * (P.U + P.E0) :=
    mul_le_mul_of_nonneg_right (by linarith) hA
  unfold cinf Qcc
  linarith
end IxMeans.MeansPack
