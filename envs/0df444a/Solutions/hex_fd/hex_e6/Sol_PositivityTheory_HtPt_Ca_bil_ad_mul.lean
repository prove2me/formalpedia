-- Prove2me | solution 1 for PositivityTheory.HtPt.Ca.bil_ad_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-30T16:29:01.98207+00:00
-- url     : https://prove2.me/submissions/268416f3-16e4-4b4e-924f-b71d15680f98

import Definitions.hex_10.hex_27.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_Comp1IdentityLeft
import Definitions.hex_af.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_CanonA
import Definitions.hex_e9.hex_d0.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_BilinearPartAx3
import Theorems.hex_64.hex_9b.Thm_PositivityTheory_HtPt_Ca_axOne_compL
import Theorems.hex_59.hex_1a.Thm_PositivityTheory_HtPt_Ca_axOne_compR
import Theorems.hex_20.hex_f1.Thm_PositivityTheory_HtPt_Ca_bil_compL
import Theorems.hex_93.hex_38.Thm_PositivityTheory_HtPt_Ca_bil_compR
import Theorems.hex_a0.hex_4d.Thm_PositivityTheory_HtPt_Ca_ax_ad
import Theorems.hex_07.hex_4c.Thm_PositivityTheory_HtPt_Ca_bil_mul_left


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
theorem _root_.solution (B : FB R d O) (a b : O) : bil (B.ad (a * b)) 1 1 =
    (rho B b).transpose * bil (B.ad a) 1 1 + bil (B.ad b) 1 1 * rho B (star a) := by
  have hb : Z (B.A.act b) := B.A.const b
  have hs : Z (B.A.act (star a)) := B.A.const (star a)
  rw [B.ad_mul, bil_mul_left (axOne_compL (ax_ad B a) hb) (axOne_compR (ax_ad B b) hs),
    bil_compL (ax_ad B a) hb, bil_compR (ax_ad B b) hs]
  rfl
end PositivityTheory.HtPt.Ca
