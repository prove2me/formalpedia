-- Prove2me | Theorems.hex_3e.hex_6b.Thm_PositivityTheory_HtPt_Cb_prod_w
-- name    : PositivityTheory.HtPt.Cb.prod_w
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:36:46.230458+00:00
-- url     : https://prove2.me/theorems/3e6b0f6c-18ca-42ef-a484-8c3bf397173c
-- title:
--   Cb: prod w
-- statement:
--   The Cb construction uses the prod w property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/CoeffEvPowOne.lean#L27-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/CoeffEvPowOne.lean#L27-L32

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
variable {R : Type} [CommRing R] {σ : Type} [Finite σ]

theorem PositivityTheory.HtPt.Cb.prod_w (w : σ → ℕ) (m : σ →₀ ℕ) :
    (m.prod fun s e => ((X s : MvPowerSeries σ R) ^ w s) ^ e) = monomial (scl w m) 1 := by sorry
