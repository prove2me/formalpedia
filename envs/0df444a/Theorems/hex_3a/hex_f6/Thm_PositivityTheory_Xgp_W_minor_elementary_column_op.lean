-- Prove2me | Theorems.hex_3a.hex_f6.Thm_PositivityTheory_Xgp_W_minor_elementary_column_op
-- name    : PositivityTheory.Xgp.W.minor_elementary_column_op
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T23:01:31.895716+00:00
-- url     : https://prove2.me/theorems/3af63cce-aa80-5374-a25e-b9c5c8abc2a6
-- title:
--   W: minor elementary column op
-- statement:
--   The W construction uses the minor elementary column op property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/MinorElementaryColumnOp.lean#L24-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/MinorElementaryColumnOp.lean#L24-L80

import Mathlib
import Definitions.hex_43.hex_15.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_IsBlockMapInitialVertex
import Definitions.hex_ef.hex_69.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ElementaryFactorCommutation
import Definitions.hex_2b.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BlockDiagonalMinorVanishing
import Definitions.hex_d5.hex_72.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MinorElementaryColumnOp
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
attribute [local instance 2000] PositivityTheory.Xgp.W.intAlg3
open GlobalTheory.CompanionTheory.Ar.PB.CovGraph.GenIdeal GlobalTheory.CompanionTheory.Ar.PB.WSq
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ] {L : Type} [Field L]
variable {R : Type} [CommRing R] {N j : ℕ}

theorem PositivityTheory.Xgp.W.minor_elementary_column_op (h : Matrix (Fin N) (Fin N) R) (S I : Finset (Fin N)) {ca cb : Fin N} (hca : ca ∈ S)
    (hle : ∀ c ∈ S, c ≤ ca) (hlt : ca < cb) (t : R) :
    minorIJ (h * (1 + Matrix.single cb ca t)) I S = minorIJ h I S + t * minorIJ h I (insert cb (S.erase ca)) := by sorry
