-- Prove2me | Theorems.hex_1a.hex_65.Thm_PositivityTheory_Xgp_W_minor_updateCol_lin
-- name    : PositivityTheory.Xgp.W.minor_updateCol_lin
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:09:26.167129+00:00
-- url     : https://prove2.me/theorems/1a65e2fd-6f87-5184-84c3-7f3fdec74a69
-- title:
--   W: minor update Col lin
-- statement:
--   The W construction uses the minor update Col lin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/MinorUpdateColLin.lean#L35-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/MinorUpdateColLin.lean#L35-L50

import Mathlib
import Definitions.hex_21.hex_c4.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MCoordIdealLeOfHomog
import Definitions.hex_1b.hex_fe.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MinorUpdateColLin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped Classical
noncomputable section
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.W
open GlobalTheory.CompanionTheory.Ar.PB.MinorCalc
variable {N j : ℕ}
variable {R : Type} [CommRing R]

theorem PositivityTheory.Xgp.W.minor_updateCol_lin (A : Matrix (Fin N) (Fin N) R) (I J : Finset (Fin N)) {c : Fin N} (hc : c ∈ J)
    (β δ : R) (v w : Fin N → R) :
    minorIJ (A.updateCol c (β • v + δ • w)) I J =
      β * minorIJ (A.updateCol c v) I J + δ * minorIJ (A.updateCol c w) I J := by sorry
