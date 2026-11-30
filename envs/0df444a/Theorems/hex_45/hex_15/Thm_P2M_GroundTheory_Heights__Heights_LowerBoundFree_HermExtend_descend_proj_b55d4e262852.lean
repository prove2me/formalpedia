-- Prove2me | Theorems.hex_45.hex_15.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermExtend_descend_proj_b55d4e262852
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermExtend_descend_proj_b55d4e262852
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T14:25:17.660549+00:00
-- url     : https://prove2.me/theorems/4515888a-8e55-59ee-bd85-7a180cc1405a
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Herm Extend descend proj b55d4e262852: P2 M Ground Theory Heights  Heights Lower Bound Free Herm Extend descend proj b55d4e262852
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Herm Extend descend proj b55d4e262852 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Herm Extend descend proj b55d4e262852 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PHermExtend.lean#L202-L210
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PHermExtend.lean#L202-L210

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
variable {P : Ideal (MRing ι)} {a : K → ℤ} {F : ((Σ k, ι k) → ℂ) → ℝ}

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermExtend_descend_proj_b55d4e262852
    (hF : ∀ z ∈ mcPts P, ∀ c : K → ℂ, (∀ k, c k ≠ 0) → F (torusSmul c z) = (∏ k, ‖c k‖ ^ a k) * F z)
    {w : (Σ k, ι k) → ℂ} (hw : w ∈ mcPts P) : descend P a F (proj w) = logRatio a F w := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«HermExtend».«descend_proj» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermExtend_descend_proj_b55d4e262852
