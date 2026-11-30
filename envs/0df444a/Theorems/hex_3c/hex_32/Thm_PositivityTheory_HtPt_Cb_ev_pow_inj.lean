-- Prove2me | Theorems.hex_3c.hex_32.Thm_PositivityTheory_HtPt_Cb_ev_pow_inj
-- name    : PositivityTheory.HtPt.Cb.ev_pow_inj
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T05:08:38.895032+00:00
-- url     : https://prove2.me/theorems/3c32e4ec-eb97-5924-8aa0-a6ba0b7deb24
-- title:
--   Cb: ev pow inj
-- statement:
--   The Cb construction uses the ev pow inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/CoeffEvPowOne.lean#L100-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/CoeffEvPowOne.lean#L100-L102

import Definitions.hex_d7.hex_1a.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CbBase
import Definitions.hex_d0.hex_a6.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CoeffEvPowOne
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
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
open ReciprocityTheory.ChartRestriction.G.TB
variable {R : Type} [CommRing R] {d : ℕ} (p : ℕ)
variable [hp : Fact p.Prime]

theorem PositivityTheory.HtPt.Cb.ev_pow_inj {f g : PS R 1 d} (h : ev (n := 1) ![ptPow R d p 0] f = ev ![ptPow R d p 0] g) : f = g := by sorry
