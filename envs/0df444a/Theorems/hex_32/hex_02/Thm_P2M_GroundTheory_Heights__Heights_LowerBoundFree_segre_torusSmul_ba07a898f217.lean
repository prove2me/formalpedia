-- Prove2me | Theorems.hex_32.hex_02.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_segre_torusSmul_ba07a898f217
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_segre_torusSmul_ba07a898f217
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T14:37:50.723232+00:00
-- url     : https://prove2.me/theorems/32024f01-cd1e-570f-98bd-db4f7dea3a5b
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free segre torus Smul ba07a898f217: P2 M Ground Theory Heights  Heights Lower Bound Free segre torus Smul ba07a898f217
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free segre torus Smul ba07a898f217 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free segre torus Smul ba07a898f217 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PBoundaryPtsNull.lean#L11-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PBoundaryPtsNull.lean#L11-L14

import Mathlib
import Definitions.hex_1f.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsBoundaryPtsNull
import Definitions.hex_9e.hex_26.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PBoundaryPtsNull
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
open MvPolynomial MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_segre_torusSmul_ba07a898f217 {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] (c : K → ℂ)
    (z : (Σ k, ι k) → ℂ) : segre (torusSmul c z) = (∏ k, c k) • segre z := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«segre_torusSmul» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_segre_torusSmul_ba07a898f217
