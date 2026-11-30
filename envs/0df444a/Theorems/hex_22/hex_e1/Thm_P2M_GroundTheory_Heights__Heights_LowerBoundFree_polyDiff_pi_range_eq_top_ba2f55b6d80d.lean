-- Prove2me | Theorems.hex_22.hex_e1.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_polyDiff_pi_range_eq_top_ba2f55b6d80d
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_polyDiff_pi_range_eq_top_ba2f55b6d80d
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T10:46:14.260142+00:00
-- url     : https://prove2.me/theorems/22e1bafb-99e4-5345-bce4-c28d167788b9
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free poly Diff pi range eq top ba2f55b6d80d: P2 M Ground Theory Heights  Heights Lower Bound Free poly Diff pi range eq top ba2f55b6d80d
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free poly Diff pi range eq top ba2f55b6d80d construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free poly Diff pi range eq top ba2f55b6d80d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PLevelSetLocalInj.lean#L63-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PLevelSetLocalInj.lean#L63-L76

import Mathlib
import Definitions.hex_72.hex_67.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsLevelSetLocalInj
import Definitions.hex_ec.hex_0c.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PLevelSetLocalInj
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
open MvPolynomial

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_polyDiff_pi_range_eq_top_ba2f55b6d80d {J R : Type} [Fintype J] [Fintype R] (f : R → MvPolynomial J ℂ)
    (w₀ : J → ℂ) (hli : LinearIndependent ℂ (fun i => fun j => eval w₀ (pderiv j (f i)))) :
    LinearMap.range ((ContinuousLinearMap.pi fun i => polyDiff (f i) w₀ : (J → ℂ) →L[ℂ] (R → ℂ)) :
      (J → ℂ) →ₗ[ℂ] (R → ℂ)) = ⊤ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«polyDiff_pi_range_eq_top» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_polyDiff_pi_range_eq_top_ba2f55b6d80d
