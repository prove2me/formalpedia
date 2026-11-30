-- Prove2me | Theorems.hex_20.hex_74.Thm_P2M_PositivityTheory_Xgp_W_zpow_sum__9a57b1ec8eea
-- name    : P2M_PositivityTheory_Xgp_W_zpow_sum__9a57b1ec8eea
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:44:46.351725+00:00
-- url     : https://prove2.me/theorems/20745d31-02bb-56ce-871b-9127717d766c
-- title:
--   P2 M Positivity Theory Xgp W zpow sum  9a57b1ec8eea: P2 M Positivity Theory Xgp W zpow sum  9a57b1ec8eea
-- statement:
--   The P2 M Positivity Theory Xgp W zpow sum  9a57b1ec8eea construction uses the P2 M Positivity Theory Xgp W zpow sum  9a57b1ec8eea property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/ExistsFlagFrame.lean#L29-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/ExistsFlagFrame.lean#L29-L32

import Mathlib
import Definitions.hex_b9.hex_2f.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MinorColsBEqZero
import Definitions.hex_76.hex_63.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_ExistsFlagFrame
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
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.W
open GlobalTheory.CompanionTheory.Ar.PB.MinorCalc
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ] {L : Type} [Field L]
  {y : (Σ k, ι k) → Φ} {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N j : ℕ} (M : FlagModel y Ψ N j)

theorem P2M_PositivityTheory_Xgp_W_zpow_sum__9a57b1ec8eea {σ : Type} (S : Finset σ) {x : L} (hx : x ≠ 0) (n : σ → ℤ) : x ^ (∑ p ∈ S, n p) = ∏ p ∈ S, x ^ n p := by sorry

alias «PositivityTheory».«Xgp».«W».«zpow_sum'» := P2M_PositivityTheory_Xgp_W_zpow_sum__9a57b1ec8eea
