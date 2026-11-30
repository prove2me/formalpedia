-- Prove2me | Theorems.hex_3d.hex_28.Thm_PositivityTheory_HtPt_Twpdiv_incl_lev
-- name    : PositivityTheory.HtPt.Twpdiv.incl_lev
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T13:19:55.481384+00:00
-- url     : https://prove2.me/theorems/3d281bb1-0106-5fc2-a8fd-45ee745c629b
-- title:
--   Twpdiv: incl lev
-- statement:
--   The Twpdiv construction uses the incl lev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/Twpdiv.lean#L41-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/Twpdiv.lean#L41-L41

import Definitions.hex_ad.hex_a8.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_IsPolLatticePlane
import Definitions.hex_0a.hex_cc.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_TwpdivHopf
import Definitions.hex_58.hex_b3.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_TwpdivTate
import Definitions.hex_56.hex_3b.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_Twpdiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Twpdiv
open TensorProduct GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup WithConv GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.HT Coalgebra Bialgebra
variable {La : Type} [AddCommGroup La] (p : ℕ)

theorem PositivityTheory.HtPt.Twpdiv.incl_lev (n : ℕ) (a : La) : incl p n (lev p n a) = lev p (n + 1) (p • a) := by sorry
