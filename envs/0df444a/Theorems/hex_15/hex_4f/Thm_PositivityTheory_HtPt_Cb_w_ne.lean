-- Prove2me | Theorems.hex_15.hex_4f.Thm_PositivityTheory_HtPt_Cb_w_ne
-- name    : PositivityTheory.HtPt.Cb.w_ne
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T11:23:36.115833+00:00
-- url     : https://prove2.me/theorems/154fc886-31e9-447c-aada-7110ef4a54e4
-- title:
--   Cb: w ne
-- statement:
--   The Cb construction uses the w ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/CoeffEvPowOne.lean#L97-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/CoeffEvPowOne.lean#L97-L98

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

theorem PositivityTheory.HtPt.Cb.w_ne {n : ℕ} [NeZero n] (s : Fin n × Fin d) : (if s.1 = 0 then p else 1) ≠ 0 := by sorry
