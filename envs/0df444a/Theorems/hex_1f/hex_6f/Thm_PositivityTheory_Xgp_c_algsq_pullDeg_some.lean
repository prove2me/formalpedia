-- Prove2me | Theorems.hex_1f.hex_6f.Thm_PositivityTheory_Xgp_c_algsq_pullDeg_some
-- name    : PositivityTheory.Xgp.c_algsq.pullDeg_some
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T23:46:13.45605+00:00
-- url     : https://prove2.me/theorems/1f6f57cf-d4b3-550b-bd60-f72d5211e389
-- title:
--   c algsq: pull Deg some
-- statement:
--   The c algsq construction uses the pull Deg some property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/PullDegSome.lean#L69-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/PullDegSome.lean#L69-L79

import Mathlib
import Definitions.hex_50.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogPeriodStatement
import Definitions.hex_e5.hex_0d.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_PullDegSome
import Theorems.hex_fe.hex_8f.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_AddBlockFunctionField_pullDeg_some_99ecb9fc8367
import Theorems.hex_9a.hex_9c.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_pullDeg_some_4a0cbc5e102b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open GlobalTheory.CompanionTheory.Ar.PB.WSq
noncomputable section
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.c_algsq
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem PositivityTheory.Xgp.c_algsq.pullDeg_some (xi : K → ℤ) (o : Option K) : pullDeg (some : K → Option K) xi o = o.elim 0 xi := by sorry
