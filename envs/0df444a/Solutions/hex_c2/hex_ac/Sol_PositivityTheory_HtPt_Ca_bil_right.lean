-- Prove2me | solution 1 for PositivityTheory.HtPt.Ca.bil_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T23:37:16.383848+00:00
-- url     : https://prove2.me/submissions/86c19048-c5af-4109-b71f-68a528bfafa3

import Definitions.hex_74.hex_fe.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GermCompOneAssocOfConstantCoeffZero
import Definitions.hex_10.hex_27.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_Comp1IdentityLeft
import Theorems.hex_24.hex_34.Thm_P2M_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_coeff_ev_swap__ca766616f6db
import Theorems.hex_f1.hex_56.Thm_PositivityTheory_HtPt_Ca_coeff_add_single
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
namespace PositivityTheory.HtPt.Ca
theorem _root_.solution (f : PS R 2 d) (m : ℕ) (i j : Fin d) :
    bil f m 1 i j = coeff (Finsupp.single ((0 : Fin 1), i) m)
      (ev (n := 1) ![pt R d 0, 0] (pderiv R ((1 : Fin 2), j) f)) := by
  rw [coeff_ev_zero_right, Finsupp.embDomain_single]
  have h0 : (Finsupp.single (eXv d ((0 : Fin 1), i)) m) ((1 : Fin 2), j) = 0 := by
    show (Finsupp.single ((0 : Fin 2), i) m) ((1 : Fin 2), j) = 0
    simp [Finsupp.single_apply]
  rw [← coeff_add_single _ _ h0]
  rfl
end PositivityTheory.HtPt.Ca
