-- Prove2me | Theorems.hex_3a.hex_86.Thm_GlobalTheory_AmbMetric_cInfAt_one_sub
-- name    : GlobalTheory.AmbMetric.cInfAt_one_sub
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T10:13:25.331115+00:00
-- url     : https://prove2.me/theorems/3a86ea35-f5fa-5f06-b14d-2f39cb3984a3
-- title:
--   Amb Metric: c Inf At one sub
-- statement:
--   The Amb Metric construction uses the c Inf At one sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/ArakelovSingularities/MetricPart.lean#L25-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/ArakelovSingularities/MetricPart.lean#L25-L26

import Mathlib
import Definitions.hex_31.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsClosedImmersionGenericPoint
import Definitions.hex_59.hex_1a.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ArakelovSingularities_MetricPart
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Set Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Points GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.Cartier
open ReciprocityTheory.L2DbarEstimates (V)
open scoped ContDiff
open GlobalTheory GlobalTheory.AmbMetric
variable {k : Type} [CommRing k]
variable {P : Scheme.{0}} {q : P ⟶ Sp k} {σ : k →+* ℂ} {y : CxPts q σ}

theorem GlobalTheory.AmbMetric.cInfAt_one_sub {f : CxPts q σ → ℝ} (hf : CInfAt f y) : CInfAt (fun z => 1 - f z) y := by sorry
