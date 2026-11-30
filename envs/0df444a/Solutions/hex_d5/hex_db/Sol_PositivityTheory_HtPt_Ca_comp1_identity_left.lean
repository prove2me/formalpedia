-- Prove2me | solution 1 for PositivityTheory.HtPt.Ca.comp1_identity_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:16:19.087474+00:00
-- url     : https://prove2.me/submissions/a8d25d3f-3c88-4c88-a038-b9c124bd8f1f

import Definitions.hex_74.hex_fe.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GermCompOneAssocOfConstantCoeffZero
import Definitions.hex_10.hex_27.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_Comp1IdentityLeft
import Theorems.hex_94.hex_fa.Thm_GlobalTheory_CompanionTheory_Ar_Conj_germ_comp1_zero_point_left
import Theorems.hex_24.hex_34.Thm_P2M_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_coeff_ev_swap__ca766616f6db
import Theorems.hex_c3.hex_4c.Thm_PositivityTheory_HtPt_Ca_Z_pt
import Theorems.hex_c6.hex_7a.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_coeff_ev_zero_left
import Theorems.hex_6b.hex_8d.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_coeff_ev_zero_right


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
open ReciprocityTheory.ChartRestriction.G.TB.WickVanishing (eXv eZ swE coeff_ev_zero_left coeff_ev_zero_right coeff_ev_swap')
variable {R : Type} [CommRing R] {d : ℕ}
variable {O : Type} [CommRing O] [StarRing O]
namespace PositivityTheory.HtPt.Ca
theorem _root_.solution {n : ℕ} (j : Fin n) : comp1 (pt R d 0) (pt R d j) = pt R d j := germ_comp1_zero_point_left _ (Z_pt j)
end PositivityTheory.HtPt.Ca
