-- Prove2me | solution 2 for PositivityTheory.HtPt.Ca.bil_ad_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T15:38:38.840693+00:00
-- url     : https://prove2.me/submissions/ec7304c0-7ee7-45d6-9972-6dcd4ebd25b1

import Definitions.hex_10.hex_27.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_Comp1IdentityLeft
import Definitions.hex_af.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_CanonA
import Definitions.hex_e9.hex_d0.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_BilinearPartAx3
import Theorems.hex_23.hex_24.Thm_PositivityTheory_HtPt_Ca_bilinear_part_ax3
import Theorems.hex_a0.hex_4d.Thm_PositivityTheory_HtPt_Ca_ax_ad
import Theorems.hex_11.hex_a1.Thm_PositivityTheory_HtPt_Ca_Z_comp1
import Theorems.hex_c3.hex_4c.Thm_PositivityTheory_HtPt_Ca_Z_pt
import Theorems.hex_fe.hex_15.Thm_PositivityTheory_HtPt_Ca_ax3_ph1
import Theorems.hex_21.hex_a4.Thm_PositivityTheory_HtPt_Ca_ax3_ph2
import Theorems.hex_61.hex_10.Thm_PositivityTheory_HtPt_Ca_axOne_mul
import Theorems.hex_f9.hex_4d.Thm_PositivityTheory_HtPt_Ca_axOne_xxz
import Theorems.hex_92.hex_c9.Thm_PositivityTheory_HtPt_Ca_axOne_xzz
import Theorems.hex_07.hex_4c.Thm_PositivityTheory_HtPt_Ca_bil_mul_left
import Theorems.hex_52.hex_81.Thm_PositivityTheory_HtPt_Ca_zero_constant_triple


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
theorem _root_.solution (B : FB R d O) (a b : O) : bil (B.ad (a + b)) 1 1 = bil (B.ad a) 1 1 + bil (B.ad b) 1 1 := by
  have ha : Z (B.A.act a) := B.A.const a
  have hb : Z (B.A.act b) := B.A.const b
  have hsa : Z (B.A.act (star a)) := B.A.const (star a)
  have hsb : Z (B.A.act (star b)) := B.A.const (star b)
  have e := congrArg (fun g => bil g 1 1) (B.ad_add a b)
  have P1 := axOne_xxz (ax3_ph1 B) ha hb
  have P2 := axOne_xzz (ax3_ph2 B) hsa hsb
  rw [bil_mul_left P1 (ax_ad B _), bil_mul_left (axOne_mul (ax_ad B a) (ax_ad B b)) P2,
    bil_mul_left (ax_ad B a) (ax_ad B b),
    bilinear_part_ax3 (ax3_ph1 B) (zero_constant_triple (Z_comp1 ha (Z_pt (n := 2) 0)) (Z_comp1 hb (Z_pt (n := 2) 0)) (Z_pt 1)),
    bilinear_part_ax3 (ax3_ph2 B) (zero_constant_triple (Z_pt (n := 2) 0) (Z_comp1 hsa (Z_pt (n := 2) 1)) (Z_comp1 hsb (Z_pt (n := 2) 1)))] at e
  simpa using e
end PositivityTheory.HtPt.Ca
