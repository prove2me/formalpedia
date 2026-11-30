-- Prove2me | Theorems.hex_0f.hex_34.Thm_PositivityTheory_Xgp_W_minor_self_of_lower
-- name    : PositivityTheory.Xgp.W.minor_self_of_lower
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T09:52:28.701642+00:00
-- url     : https://prove2.me/theorems/0f34e42a-1bb1-5be0-9664-7a41fc52b0e9
-- title:
--   W: minor self of lower
-- statement:
--   The W construction uses the minor self of lower property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/MinorUpdateColLin.lean#L18-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/MinorUpdateColLin.lean#L18-L24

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

theorem PositivityTheory.Xgp.W.minor_self_of_lower (B : Matrix (Fin N) (Fin N) R) (S : Finset (Fin N))
    (hB : ∀ a ∈ S, ∀ c ∈ S, a < c → B a c = 0) : minorIJ B S S = ∏ c ∈ S, B c c := by sorry
