-- Prove2me | Theorems.hex_3e.hex_c8.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermExtend_contDiffOn_proj_fbd25445a038
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermExtend_contDiffOn_proj_fbd25445a038
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T14:25:17.571336+00:00
-- url     : https://prove2.me/theorems/3ec814fa-5357-572c-868b-148c73737407
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Herm Extend cont Diff On proj fbd25445a038: P2 M Ground Theory Heights  Heights Lower Bound Free Herm Extend cont Diff On proj fbd25445a038
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Herm Extend cont Diff On proj fbd25445a038 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Herm Extend cont Diff On proj fbd25445a038 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PHermExtend.lean#L109-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PHermExtend.lean#L109-L118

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
local notation "𝕟" => ((⊤ : ℕ∞) : WithTop ℕ∞)

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermExtend_contDiffOn_proj_fbd25445a038 : ContDiffOn ℝ 𝕟 (proj (ι := ι)) (blocksNe ι) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«HermExtend».«contDiffOn_proj» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermExtend_contDiffOn_proj_fbd25445a038
