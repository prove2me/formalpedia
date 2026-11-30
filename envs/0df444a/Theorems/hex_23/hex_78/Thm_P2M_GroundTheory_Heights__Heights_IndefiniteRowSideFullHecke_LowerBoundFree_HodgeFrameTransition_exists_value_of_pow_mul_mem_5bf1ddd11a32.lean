-- Prove2me | Theorems.hex_23.hex_78.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_LowerBoundFree_HodgeFrameTransition_exists_value_of_pow_mul_mem_5bf1ddd11a32
-- name    : P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_LowerBoundFree_HodgeFrameTransition_exists_value_of_pow_mul_mem_5bf1ddd11a32
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T12:10:30.77219+00:00
-- url     : https://prove2.me/theorems/2378e934-8527-55b5-b9b7-bd8b45e8d844
-- title:
--   P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Lower Bound Free Hodge Frame Transition exists value of pow mul mem 5bf1ddd11a32: P2 M Ground Theory Heights  Heights Indefinite Row
-- statement:
--   The P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Lower Bound Free Hodge Frame Transition exists value of pow mul mem 5bf1ddd11a32 construction uses the P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Lower Bound Free Hodge Frame Transition exists value of pow mul mem 5bf1ddd11a32 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PHodgeFrameTransition.lean#L90-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PHodgeFrameTransition.lean#L90-L101

import Mathlib
import Definitions.hex_c4.hex_1f.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsHodgeFibreSteps
import Definitions.hex_a4.hex_74.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PHodgeFrameTransition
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped Matrix
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.LowerBoundFree.HodgeFrameTransition
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_LowerBoundFree_HodgeFrameTransition_exists_value_of_pow_mul_mem_5bf1ddd11a32 {y : (Σ k, ι k) → Ω} {c : (k : K) → ι k} {z : (Σ k, ι k) → ℂ}
    (hzP : z ∈ mcPts (mCoordIdeal y)) (hyc : segreCoord y c ≠ 0) (hz : ∀ k, z ⟨k, c k⟩ ≠ 0) {g a : Ω}
    (hg : IsUnitAt y g z) {n : ℕ} (ha : g ^ n * a ∈ chartRing ℤ (segreCoord y) c) :
    ∃ v, IsValueAt y a z v := by sorry

alias «GroundTheory».«Heights₂».«Heights».«IndefiniteRowSideFullHecke».«LowerBoundFree».«HodgeFrameTransition».«exists_value_of_pow_mul_mem» := P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_LowerBoundFree_HodgeFrameTransition_exists_value_of_pow_mul_mem_5bf1ddd11a32
