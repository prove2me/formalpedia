-- Prove2me | Theorems.hex_17.hex_45.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermExtend_eq_smul_of_proj_eq_a0a71f3ea644
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermExtend_eq_smul_of_proj_eq_a0a71f3ea644
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T14:26:21.901742+00:00
-- url     : https://prove2.me/theorems/1745c304-e4ba-5c77-a489-05cb8a87438f
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Herm Extend eq smul of proj eq a0a71f3ea644: P2 M Ground Theory Heights  Heights Lower Bound Free Herm Extend eq smul of proj eq a0a71f3ea644
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Herm Extend eq smul of proj eq a0a71f3ea644 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Herm Extend eq smul of proj eq a0a71f3ea644 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PHermExtend.lean#L91-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PHermExtend.lean#L91-L94

import Mathlib
import Definitions.hex_24.hex_e6.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsHermExtend
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_fd.hex_b3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PHermExtend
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
open GroundTheory.Heights₂.Heights.LowerBoundFree.HermExtend
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermExtend_eq_smul_of_proj_eq_a0a71f3ea644 {z w : (Σ k, ι k) → ℂ} (hz : z ∈ blocksNe ι) (h : proj w = proj z) :
    ∃ c : K → ℂ, (∀ k, c k ≠ 0) ∧ z = torusSmul c w := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«HermExtend».«eq_smul_of_proj_eq» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermExtend_eq_smul_of_proj_eq_a0a71f3ea644
