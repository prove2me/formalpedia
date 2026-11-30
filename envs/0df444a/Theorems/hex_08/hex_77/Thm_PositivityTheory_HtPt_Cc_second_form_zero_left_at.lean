-- Prove2me | Theorems.hex_08.hex_77.Thm_PositivityTheory_HtPt_Cc_second_form_zero_left_at
-- name    : PositivityTheory.HtPt.Cc.second_form_zero_left_at
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T05:08:01.035134+00:00
-- url     : https://prove2.me/theorems/0877aa30-de47-50a1-88f4-b7b5dee985f8
-- title:
--   Cc: second form zero left at
-- statement:
--   The Cc construction uses the second form zero left at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/CcBase.lean#L144-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/CcBase.lean#L144-L147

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

theorem PositivityTheory.HtPt.Cc.second_form_zero_left_at {x z : Pt R n d} (hx : Z x) (hz : Z z) : ev ![0, x, z] B.ph2 = 1 := by sorry
