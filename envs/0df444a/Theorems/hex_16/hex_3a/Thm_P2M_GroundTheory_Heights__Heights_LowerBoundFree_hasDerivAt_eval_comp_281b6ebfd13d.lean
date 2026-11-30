-- Prove2me | Theorems.hex_16.hex_3a.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_hasDerivAt_eval_comp_281b6ebfd13d
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_hasDerivAt_eval_comp_281b6ebfd13d
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T15:04:25.362193+00:00
-- url     : https://prove2.me/theorems/163ad41a-36ac-508d-b17e-c578780c2491
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free has Deriv At eval comp 281b6ebfd13d: P2 M Ground Theory Heights  Heights Lower Bound Free has Deriv At eval comp 281b6ebfd13d
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free has Deriv At eval comp 281b6ebfd13d construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free has Deriv At eval comp 281b6ebfd13d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PChartVelLift.lean#L13-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PChartVelLift.lean#L13-L46

import Mathlib
import Definitions.hex_97.hex_2a.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StChartVelLift
import Definitions.hex_cf.hex_c0.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StProjHoloLocal
import Definitions.hex_0b.hex_89.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_MCoordIdealGenericPointEq
import Definitions.hex_72.hex_68.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PChartVelLift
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

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_hasDerivAt_eval_comp_281b6ebfd13d {σ : Type*} [Fintype σ] (f : MvPolynomial σ ℂ) {γ : ℂ → σ → ℂ} {w : σ → ℂ} {t : ℂ}
    (hγ : HasDerivAt γ w t) :
    HasDerivAt (fun s => eval (γ s) f) (∑ i, eval (γ t) (pderiv i f) * w i) t := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«hasDerivAt_eval_comp» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_hasDerivAt_eval_comp_281b6ebfd13d
