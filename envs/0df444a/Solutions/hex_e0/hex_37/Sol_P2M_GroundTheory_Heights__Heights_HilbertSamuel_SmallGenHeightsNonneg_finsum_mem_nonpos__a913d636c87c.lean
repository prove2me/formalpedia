-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallGenHeightsNonneg_finsum_mem_nonpos__a913d636c87c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T16:16:48.389164+00:00
-- url     : https://prove2.me/submissions/b344d792-871b-4991-82ff-b890083ada38

import Mathlib
import Definitions.hex_76.hex_30.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StSmallGenHeightsNonneg
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
import Definitions.hex_a6.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PSmallGenHeightsNonneg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MeasureTheory
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.SmallGenHeightsNonneg
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.SmallGenHeightsNonneg
theorem _root_.solution {α : Type*} (S : Set α) (f : α → ℝ) (h : ∀ x ∈ S, f x ≤ 0) :
    ∑ᶠ x ∈ S, f x ≤ 0 := by
  have : 0 ≤ -∑ᶠ x ∈ S, f x := by
    rw [← finsum_neg_distrib]
    refine finsum_nonneg fun x ↦ ?_
    rw [← finsum_neg_distrib]
    exact finsum_nonneg fun hx ↦ neg_nonneg.mpr (h x hx)
  linarith
end GroundTheory.Heights₂.Heights.HilbertSamuel.SmallGenHeightsNonneg
