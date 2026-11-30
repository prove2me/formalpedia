-- Prove2me | Theorems.hex_0e.hex_c9.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreNormPullback_norm_last_le_bceb95172eb1
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreNormPullback_norm_last_le_bceb95172eb1
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:56:49.763343+00:00
-- url     : https://prove2.me/theorems/0ec9a3c2-824c-52b4-a06a-a53e19567d60
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Norm Pullback norm last le bceb95172eb1: P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Norm Pullback norm last le bceb95172eb1
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Norm Pullback norm last le bceb95172eb1 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Norm Pullback norm last le bceb95172eb1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PFibreNormPullback.lean#L38-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PFibreNormPullback.lean#L38-L77

import Mathlib
import Definitions.hex_2a.hex_e2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsFibreNormPullback
import Definitions.hex_84.hex_8d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsFibreNormRoots
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_95.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PFibreNormPullback
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.FibreNormPullback

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreNormPullback_norm_last_le_bceb95172eb1 {n : ℕ} (a : ℕ → ℂ) (ha : a 0 = 1) {B : ℝ} (hB : 0 ≤ B)
    (hroot : ∀ w : ℂ, ∑ i ∈ Finset.range (n + 1), a i * w ^ (n - i) = 0 → ‖w‖ ≤ B) :
    ‖a n‖ ≤ B ^ n := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«FibreNormPullback».«norm_last_le» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreNormPullback_norm_last_le_bceb95172eb1
