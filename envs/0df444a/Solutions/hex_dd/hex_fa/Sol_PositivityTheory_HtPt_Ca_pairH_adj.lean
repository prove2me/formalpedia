-- Prove2me | solution 1 for PositivityTheory.HtPt.Ca.pairH_adj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-30T16:31:29.278824+00:00
-- url     : https://prove2.me/submissions/3eb7cb6d-9552-47c6-859e-b42b48f4f0cd

import Definitions.hex_10.hex_27.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_Comp1IdentityLeft
import Definitions.hex_af.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_CanonA
import Definitions.hex_e9.hex_d0.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_BilinearPartAx3
import Theorems.hex_74.hex_b8.Thm_PositivityTheory_HtPt_Ca_bil_ad_sy
import Theorems.hex_14.hex_4b.Thm_PositivityTheory_HtPt_Ca_dot_mv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Ca
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
variable {R : Type} [CommRing R] {d : ℕ}
variable {O : Type} [CommRing O] [StarRing O]
namespace PositivityTheory.HtPt.Ca
theorem _root_.solution (B : FB R d O) (a : O) (y y' : (Fin d → R) × (Fin d → R)) :
    pairH B (rhoH B a y) y' = pairH B y (rhoH B (star a) y') := by
  obtain ⟨u, v⟩ := y
  obtain ⟨u', v'⟩ := y'
  have k := congrArg (fun M => u ⬝ᵥ M.mulVec u') (bil_ad_sy B a)
  simp only [Matrix.add_mulVec, dotProduct_add] at k
  rw [dotProduct_comm u ((bil (B.ad (star a)) 1 1).transpose.mulVec u')] at k
  simp [pairH, rhoH, star_star, Matrix.sub_mulVec, Matrix.mulVec_sub]
  rw [dotProduct_comm v', dotProduct_comm ((rho B a).transpose.mulVec v') u,
    dot_mv (rho B (star a)).transpose, dot_mv (bil (B.ad a) 1 1).transpose,
    dot_mv (rho B a) u ((bil B.sy 1 1).mulVec u'), Matrix.mulVec_mulVec,
    dot_mv (rho B a) u v']
  simp only [Matrix.transpose_transpose]
  linear_combination k
end PositivityTheory.HtPt.Ca
