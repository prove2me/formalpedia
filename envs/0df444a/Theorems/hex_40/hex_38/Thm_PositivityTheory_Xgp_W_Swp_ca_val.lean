-- Prove2me | Theorems.hex_40.hex_38.Thm_PositivityTheory_Xgp_W_Swp_ca_val
-- name    : PositivityTheory.Xgp.W.Swp.ca_val
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T09:56:52.268195+00:00
-- url     : https://prove2.me/theorems/403873b2-eb2c-5e0a-922c-abce78b2da23
-- title:
--   Swp: ca val
-- statement:
--   The Swp construction uses the ca val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/MinorColsBEqZero.lean#L31-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/MinorColsBEqZero.lean#L31-L34

import Mathlib
import Definitions.hex_1b.hex_fe.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MinorUpdateColLin
import Definitions.hex_b9.hex_2f.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MinorColsBEqZero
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
open PositivityTheory.Xgp.W.Swp
variable {a b ca cb : Fin N} (s : Swp N j a b ca cb)
include s

theorem PositivityTheory.Xgp.W.Swp.ca_val : ((a : ℕ) + 1 ≤ j ∧ (ca : ℕ) = N - j + a) ∨ (j ≤ a ∧ (ca : ℕ) = a - j) := by sorry
