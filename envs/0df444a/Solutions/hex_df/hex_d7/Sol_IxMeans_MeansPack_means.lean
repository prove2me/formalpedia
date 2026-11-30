-- Prove2me | solution 1 for IxMeans.MeansPack.means
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:08:06.847141+00:00
-- url     : https://prove2.me/submissions/9e4d8e7a-5887-4cb1-a1d2-10f146d78590

import Definitions.hex_a6.hex_f4.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LeafBounds_LeafMeans_LeafMeansFree
import Definitions.hex_5e.hex_f0.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LeafBounds_PackedMeans_IndexMeans_MeansPf
import Theorems.hex_0a.hex_f7.Thm_IxMeans_MeansPack_nrm_nonneg
import Theorems.hex_d0.hex_cc.Thm_IxMeans_MeansPack_log_scale_lower_bounds
import Theorems.hex_1b.hex_90.Thm_IxMeans_MeansPack_X_nonneg
import Theorems.hex_05.hex_a4.Thm_IxMeans_MeansPack_means_b
import Theorems.hex_f2.hex_74.Thm_IxMeans_MeansPack_means_a
import Theorems.hex_22.hex_20.Thm_IxMeans_MeansPack_means_d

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
theorem _root_.solution (h : Rows P) (ha : P.IntermediateScaleBounds) (hd : P.HeightGapBound) (he : P.SpreadBoundVariant) (h6 : P.I6) (hp : P.PrimeSum) (h7 : P.I7)
    {Ca Cb : ℝ} (hCa : P.indexMeanConstant ≤ Ca) (hCb : Ce + 105 ≤ Cb) :
    Formalism.L2.Indef.Tree.ArchimedeanLeafBounds.Cuts.SlopeMeansBounds P.X P.sl (P.T : ℝ) P.LL0 P.U P.E0 P.cc P.Qcc Ca Cb := by
  obtain ⟨_, hLL1, _, _⟩ := P.log_scale_lower_bounds h
  have hT : (0 : ℝ) ≤ P.T := Nat.cast_nonneg _
  have hD : (0 : ℝ) ≤ P.D := Nat.cast_nonneg _
  have hU1 : 0 ≤ P.U1 := P.nrm_nonneg _
  have hA : 0 ≤ P.U + P.E0 := by
    obtain ⟨ha1, _⟩ := ha
    nlinarith [mul_nonneg hT hU1, mul_nonneg (by linarith : (0:ℝ) ≤ P.D + 1) hU1]
  refine ⟨P.X_nonneg h, ?_, P.means_d h ha hCa, ?_⟩
  · exact P.means_b h hd he h7
  · have k := P.means_a h ha h6 hp
    have k2 : (Ce + 105) * (P.LL0 * (P.U + P.E0)) ≤ Cb * (P.LL0 * (P.U + P.E0)) :=
      mul_le_mul_of_nonneg_right hCb (mul_nonneg (by linarith) hA)
    linarith
end IxMeans.MeansPack
