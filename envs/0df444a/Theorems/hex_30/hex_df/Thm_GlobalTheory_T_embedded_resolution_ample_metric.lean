-- Prove2me | Theorems.hex_30.hex_df.Thm_GlobalTheory_T_embedded_resolution_ample_metric
-- name    : GlobalTheory.T.embedded_resolution_ample_metric
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T01:31:35.352934+00:00
-- url     : https://prove2.me/theorems/30df5102-a23d-5816-aa00-59f12bf49ab0
-- title:
--   T: embedded resolution ample metric
-- statement:
--   The T construction uses the embedded resolution ample metric property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/EmbeddedResolutionAmpleMetricStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/EmbeddedResolutionAmpleMetricStatement.lean#L9-L10

import Mathlib
import Definitions.hex_01.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_EmbeddedResolutionAmpleMetric
import Definitions.hex_b9.hex_12.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSncModel
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_d7.hex_62.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Proportional
import Definitions.hex_ec.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_EmbeddedResolutionAmpleMetricStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.PB Filter Topology
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IsBlockMap pullDeg)
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.embedded_resolution_ample_metric : ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (P J : Ideal (MRing ι)) (e : ℕ) (R : AnLogRes P J e), IsEmbedded R.A P R.U R.lift → ∃ Amp : HermLine ι, IsSmoothHerm Amp ∧ IsPotential R.A (potOf R Amp) ∧ IsPosPot R.A (potOf R Amp) := by sorry
