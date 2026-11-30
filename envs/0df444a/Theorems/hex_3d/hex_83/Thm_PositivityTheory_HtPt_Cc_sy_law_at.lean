-- Prove2me | Theorems.hex_3d.hex_83.Thm_PositivityTheory_HtPt_Cc_sy_law_at
-- name    : PositivityTheory.HtPt.Cc.sy_law_at
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T05:08:01.057135+00:00
-- url     : https://prove2.me/theorems/3d8338f8-98ed-5be6-96c7-bbcf6f569821
-- title:
--   Cc: sy law at
-- statement:
--   The Cc construction uses the sy law at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/CcBase.lean#L127-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/CcBase.lean#L127-L132

import Definitions.hex_9f.hex_5d.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_GermComp1ZeroPointLeft
import Definitions.hex_5a.hex_22.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_AddCharMemValuationSubring
import Definitions.hex_1a.hex_f6.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CcBase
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
variable {R : Type} [CommRing R] {d : ℕ}
variable {O : Type} [CommRing O] [StarRing O] (B : FB R d O) {n : ℕ}

theorem PositivityTheory.HtPt.Cc.sy_law_at {x z w : Pt R n d} (hx : Z x) (hz : Z z) (hw : Z w) :
    ev ![x, z, w] B.ph2 * ev ![x, z] B.sy * ev ![x, w] B.sy =
      ev ![x, addOf B.G.F z w] B.sy * ev ![z, w, x] B.ph1 := by sorry
