-- Prove2me | solution 1 for PositivityTheory.HtPt.Ca.ev_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T00:07:27.60562+00:00
-- url     : https://prove2.me/submissions/3bb0c1d3-bb28-4f83-b820-e9db0daf0d22

import Definitions.hex_9f.hex_5d.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_GermComp1ZeroPointLeft
import Definitions.hex_21.hex_b1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ChartChgPfTP
import Definitions.hex_74.hex_fe.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GermCompOneAssocOfConstantCoeffZero
import Theorems.hex_8a.hex_88.Thm_P2M_ReciprocityTheory_ChartRestriction_G_TB_ChartChgPfTP_ev_zero__e4db902c9c73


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
namespace PositivityTheory.HtPt.Ca
theorem _root_.solution {m n : ℕ} {a : Fin m → Pt R n d} (ha : ZZ a) : ev a (0 : PS R m d) = 0 :=
  ReciprocityTheory.ChartRestriction.G.TB.ChartChgPfTP.ev_zero' ha
end PositivityTheory.HtPt.Ca
