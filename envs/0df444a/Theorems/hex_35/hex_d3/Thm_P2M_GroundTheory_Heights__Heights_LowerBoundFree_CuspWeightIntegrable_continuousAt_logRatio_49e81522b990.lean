-- Prove2me | Theorems.hex_35.hex_d3.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_CuspWeightIntegrable_continuousAt_logRatio_49e81522b990
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_CuspWeightIntegrable_continuousAt_logRatio_49e81522b990
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T14:36:40.05859+00:00
-- url     : https://prove2.me/theorems/35d3dab9-f93c-5c04-b8a5-1dde3501f8a1
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Cusp Weight Integrable continuous At log Ratio 49e81522b990: P2 M Ground Theory Heights  Heights Lower Bound Free Cusp Weight Integrable continuous
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Cusp Weight Integrable continuous At log Ratio 49e81522b990 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Cusp Weight Integrable continuous At log Ratio 49e81522b990 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PTpCuspIntegrable.lean#L28-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PTpCuspIntegrable.lean#L28-L32

import Mathlib
import Definitions.hex_7a.hex_20.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsTpCuspIntegrable
import Definitions.hex_ca.hex_6d.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsModelLogIntegrable
import Definitions.hex_07.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsBoundaryNull
import Definitions.hex_77.hex_2e.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_GlueCharts
import Definitions.hex_c5.hex_15.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PTpCuspIntegrable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
open ReciprocityTheory.AnForm.M (FinHolAtlas)
open GroundTheory.Heights₂.Heights.LowerBoundFree.CuspWeightIntegrable
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_CuspWeightIntegrable_continuousAt_logRatio_49e81522b990 {A A' : HermLine ι} (hA : IsSmoothHerm A) (hA' : IsSmoothHerm A')
    {z : (Σ k, ι k) → ℂ} (hz : ∀ k, ∃ i, z ⟨k, i⟩ ≠ 0) : ContinuousAt (logRatio A A') z := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«CuspWeightIntegrable».«continuousAt_logRatio» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_CuspWeightIntegrable_continuousAt_logRatio_49e81522b990
