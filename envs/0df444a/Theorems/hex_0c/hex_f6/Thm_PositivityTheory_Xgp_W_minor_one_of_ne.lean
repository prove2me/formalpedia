-- Prove2me | Theorems.hex_0c.hex_f6.Thm_PositivityTheory_Xgp_W_minor_one_of_ne
-- name    : PositivityTheory.Xgp.W.minor_one_of_ne
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:09:23.131403+00:00
-- url     : https://prove2.me/theorems/0cf6dbfc-2c4b-522a-93fd-77300339a890
-- title:
--   W: minor one of ne
-- statement:
--   The W construction uses the minor one of ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/MinorUpdateColLin.lean#L79-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/MinorUpdateColLin.lean#L79-L81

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

theorem PositivityTheory.Xgp.W.minor_one_of_ne {I J : Finset (Fin N)} {a : Fin N} (ha : a ∈ I) (hb : a ∉ J) :
    minorIJ (1 : Matrix (Fin N) (Fin N) R) I J = 0 := by sorry
