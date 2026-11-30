-- Prove2me | Theorems.hex_1e.hex_f6.Thm_PositivityTheory_HtPt_Cc_conjInj_iff_fromRows
-- name    : PositivityTheory.HtPt.Cc.conjInj_iff_fromRows
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T05:07:37.82915+00:00
-- url     : https://prove2.me/theorems/1ef6a5e6-ffeb-500f-b024-eb540d964648
-- title:
--   Cc: conj Inj iff from Rows
-- statement:
--   The Cc construction uses the conj Inj iff from Rows property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/CcInjAlg.lean#L15-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/CcInjAlg.lean#L15-L22

import Definitions.hex_56.hex_9e.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MapFirstPower
import Definitions.hex_ae.hex_20.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CcInjAlg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Cc

theorem PositivityTheory.HtPt.Cc.conjInj_iff_fromRows {R : Type} [CommRing R] {d : ℕ} {O : Type} [CommRing O] [StarRing O] (B : FB R d O)
    (p : ℕ) : ConjInj B p ↔ Function.Injective (Matrix.fromRows (hw B p) (am B p).transpose).mulVec := by sorry
