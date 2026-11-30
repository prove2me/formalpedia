-- Prove2me | solution 1 for IxMeans.MeansPack.log_scale_lower_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:23:37.896181+00:00
-- url     : https://prove2.me/submissions/c22e771e-e2af-48cc-ae4f-95ad7eae04e5

import Definitions.hex_a6.hex_f4.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LeafBounds_LeafMeans_LeafMeansFree
import Definitions.hex_5e.hex_f0.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LeafBounds_PackedMeans_IndexMeans_MeansPf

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
theorem _root_.solution (h : Rows P) :
    P.L ≤ P.LL0 ∧ 1 ≤ P.LL0 ∧ 1 < Real.log P.x ∧ 0 ≤ Real.log (P.b * P.rd) := by
  have hrd := h.hrd
  have hbr : Real.log (P.b * P.rd) = P.L + Real.log P.rd := by
    unfold L; rw [Real.log_mul h.hb.ne' (by linarith)]
  have hlrd : 0 ≤ Real.log P.rd := Real.log_nonneg hrd
  have hlx0 : 0 ≤ Real.log P.x := Real.log_nonneg h.hx
  have hlx1 : 1 < Real.log P.x := by
    by_contra hc
    push_neg at hc
    have : Real.log (Real.log P.x) ≤ 0 := Real.log_nonpos hlx0 hc
    linarith [h.hllx]
  have hL := h.hL
  have hbr0 : 0 ≤ Real.log (P.b * P.rd) := by rw [hbr]; linarith
  have h1 : Real.log (P.b * P.rd) ≤ Real.log (P.b * P.rd) * Real.log (Real.log P.x) := by
    nlinarith [h.hllx]
  have hab := abs_nonneg P.Lp
  refine ⟨?_, ?_, hlx1, hbr0⟩
  · unfold LL0; linarith
  · unfold LL0; linarith
end IxMeans.MeansPack
