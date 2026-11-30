-- Prove2me | Theorems.hex_0d.hex_83.Thm_PositivityTheory_HtPt_Cb_scl_inj
-- name    : PositivityTheory.HtPt.Cb.scl_inj
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T05:07:22.618545+00:00
-- url     : https://prove2.me/theorems/0d833a09-48b1-5fe7-9f16-c12a84fb3b83
-- title:
--   Cb: scl inj
-- statement:
--   The Cb construction uses the scl inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/CoeffEvPowOne.lean#L18-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/CoeffEvPowOne.lean#L18-L21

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

theorem PositivityTheory.HtPt.Cb.scl_inj {w : σ → ℕ} (hw : ∀ s, w s ≠ 0) : Function.Injective (scl w) := by sorry
