-- Prove2me | Theorems.hex_33.hex_f8.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermExtend_exists_smooth_descend_8181a2d56b17
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermExtend_exists_smooth_descend_8181a2d56b17
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T14:28:01.400686+00:00
-- url     : https://prove2.me/theorems/33f8c424-929c-5ef1-a11d-2c2ebb2c74d4
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Herm Extend exists smooth descend 8181a2d56b17: P2 M Ground Theory Heights  Heights Lower Bound Free Herm Extend exists smooth descend 8181a2d56b17
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Herm Extend exists smooth descend 8181a2d56b17 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Herm Extend exists smooth descend 8181a2d56b17 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PHermExtend.lean#L250-L284
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PHermExtend.lean#L250-L284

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
open scoped Manifold

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermExtend_exists_smooth_descend_8181a2d56b17 (hP : IsMultiHomogIdeal P) (hpos : ∀ z ∈ mcPts P, 0 < F z)
    (hF : ∀ z ∈ mcPts P, ∀ c : K → ℂ, (∀ k, c k ≠ 0) → F (torusSmul c z) = (∏ k, ‖c k‖ ^ a k) * F z)
    (hS : SmoothAlong (mcPts P) F) :
    ∃ g : ((Σ k, ι k × ι k) → ℂ) → ℝ, ContDiff ℝ 𝕟 g ∧ ∀ z ∈ mcPts P, g (proj z) = logRatio a F z := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«HermExtend».«exists_smooth_descend» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermExtend_exists_smooth_descend_8181a2d56b17
