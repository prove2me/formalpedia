-- Prove2me | Theorems.hex_16.hex_ba.Thm_P2M_PositivityTheory_Xgp_c_algsq_LC_prod_xi__1c2d2a84182c
-- name    : P2M_PositivityTheory_Xgp_c_algsq_LC_prod_xi__1c2d2a84182c
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T23:31:04.214162+00:00
-- url     : https://prove2.me/theorems/16ba83d3-e928-5050-84dc-47b2fe6935b8
-- title:
--   P2 M Positivity Theory Xgp c algsq LC prod xi  1c2d2a84182c: P2 M Positivity Theory Xgp c algsq LC prod xi  1c2d2a84182c
-- statement:
--   The P2 M Positivity Theory Xgp c algsq LC prod xi  1c2d2a84182c construction uses the P2 M Positivity Theory Xgp c algsq LC prod xi  1c2d2a84182c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/MinorEmpty.lean#L42-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/MinorEmpty.lean#L42-L45

import Mathlib
import Definitions.hex_50.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogPeriodStatement
import Definitions.hex_3f.hex_37.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MinorEmpty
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
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.c_algsq PositivityTheory.Xgp.c_algsq.LC
open GlobalTheory.CompanionTheory.Ar.PB.CPts
variable {N j : ℕ} {a b ca cb : Fin N} {L : Type} [Field L]

theorem P2M_PositivityTheory_Xgp_c_algsq_LC_prod_xi__1c2d2a84182c {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] (τ : Ψ) (D : Ψ × Fin N → L) :
    ∏ p, D p ^ xiCoef τ a p = ∏ i, D (τ, i) ^ xiCoef τ a (τ, i) := by sorry

alias «PositivityTheory».«Xgp».«c_algsq».«LC».«prod_xi'» := P2M_PositivityTheory_Xgp_c_algsq_LC_prod_xi__1c2d2a84182c
