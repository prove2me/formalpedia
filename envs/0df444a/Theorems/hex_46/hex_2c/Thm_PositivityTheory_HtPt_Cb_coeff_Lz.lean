-- Prove2me | Theorems.hex_46.hex_2c.Thm_PositivityTheory_HtPt_Cb_coeff_Lz
-- name    : PositivityTheory.HtPt.Cb.coeff_Lz
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T05:07:08.088849+00:00
-- url     : https://prove2.me/theorems/462c89cb-50ef-5cde-a4f5-68d0692ac56b
-- title:
--   Cb: coeff Lz
-- statement:
--   The Cb construction uses the coeff Lz property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/CbAlpha.lean#L16-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/CbAlpha.lean#L16-L19

import Definitions.hex_28.hex_38.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CbFrob
import Definitions.hex_9e.hex_a8.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CbAlpha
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
variable {R : Type} [CommRing R] {d : ℕ}

theorem PositivityTheory.HtPt.Cb.coeff_Lz (f : PS R 2 d) (i j : Fin d) :
    coeff (Finsupp.single ((0 : Fin 1), i) 1) (Lz j f) = bil f 1 1 i j := by sorry
