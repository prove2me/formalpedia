-- Prove2me | Theorems.hex_22.hex_53.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_NbarSmooth_smoothAlong_pow_49c70a83a29b
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_NbarSmooth_smoothAlong_pow_49c70a83a29b
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T14:45:52.046935+00:00
-- url     : https://prove2.me/theorems/2253ab4c-c4e7-57d7-90a5-45ef92a69c81
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Nbar Smooth smooth Along pow 49c70a83a29b: P2 M Ground Theory Heights  Heights Lower Bound Free Nbar Smooth smooth Along pow 49c70a83a29b
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Nbar Smooth smooth Along pow 49c70a83a29b construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Nbar Smooth smooth Along pow 49c70a83a29b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PNbarSmooth.lean#L17-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PNbarSmooth.lean#L17-L21

import Mathlib
import Definitions.hex_8a.hex_3d.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StNbarSmooth
import Definitions.hex_f7.hex_ef.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PMuRegSmooth
import Definitions.hex_10.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PVertFactorPos
import Definitions.hex_60.hex_83.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PNbarSmooth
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
open GroundTheory.Heights₂.Heights.LowerBoundFree.NbarSmooth
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_NbarSmooth_smoothAlong_pow_49c70a83a29b {S : Set ((Σ k, ι k) → ℂ)} {f : ((Σ k, ι k) → ℂ) → ℝ} (hf : SmoothAlong S f) (n : ℕ) :
    SmoothAlong S fun z => f z ^ n := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«NbarSmooth».«smoothAlong_pow» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_NbarSmooth_smoothAlong_pow_49c70a83a29b
