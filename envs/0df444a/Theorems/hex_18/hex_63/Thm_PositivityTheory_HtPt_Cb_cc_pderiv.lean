-- Prove2me | Theorems.hex_18.hex_63.Thm_PositivityTheory_HtPt_Cb_cc_pderiv
-- name    : PositivityTheory.HtPt.Cb.cc_pderiv
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T04:59:08.926857+00:00
-- url     : https://prove2.me/theorems/1863ce9d-e675-4c75-a7e0-06bd6bc1a95d
-- title:
--   Cb: cc pderiv
-- statement:
--   The Cb construction uses the cc pderiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/CbBase.lean#L176-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/CbBase.lean#L176-L179

import Definitions.hex_9f.hex_5d.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_GermComp1ZeroPointLeft
import Definitions.hex_cb.hex_7f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_LogClosed
import Definitions.hex_d7.hex_1a.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CbBase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Cb
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.CompanionTheory.Ar.Conj
open ReciprocityTheory.ChartRestriction.G.TB
variable {R : Type} [CommRing R] {d : ℕ} {l m n : ℕ}

theorem PositivityTheory.HtPt.Cb.cc_pderiv (f : PS R n d) (v : Fin n × Fin d) :
    constantCoeff (pderiv R v f) = coeff (Finsupp.single v 1) f := by sorry
