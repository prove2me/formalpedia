-- Prove2me | Theorems.hex_1c.hex_13.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionDimOneQuot_det_fin_one_4978b9db05fa
-- name    : P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionDimOneQuot_det_fin_one_4978b9db05fa
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T11:54:27.164049+00:00
-- url     : https://prove2.me/theorems/1c1314aa-1946-5f13-be1c-93a93c352fd6
-- title:
--   P2 M Ground Theory Heights  Heights Effective HS Division Dim One Quot det fin one 4978b9db05fa: P2 M Ground Theory Heights  Heights Effective HS Division Dim One Quot det fin one 4978b9db05fa
-- statement:
--   The P2 M Ground Theory Heights  Heights Effective HS Division Dim One Quot det fin one 4978b9db05fa construction uses the P2 M Ground Theory Heights  Heights Effective HS Division Dim One Quot det fin one 4978b9db05fa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PDivisionDimOneQuot.lean#L34-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PDivisionDimOneQuot.lean#L34-L42

import Mathlib
import Definitions.hex_eb.hex_72.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_DivisionDimOneQuot
import Definitions.hex_54.hex_0f.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PDivisionDimOneQuot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.EffectiveHS
open Set Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GroundTheory.Heights₂.Heights.HilbertSamuel
noncomputable section
open GroundTheory.Heights₂.Heights.EffectiveHS.DivisionDimOneQuot

theorem P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionDimOneQuot_det_fin_one_4978b9db05fa (L : (Fin 1 → ℂ) →L[ℂ] (Fin 1 → ℂ)) :
    LinearMap.det (L : (Fin 1 → ℂ) →ₗ[ℂ] (Fin 1 → ℂ)) = L (fun _ => 1) 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«EffectiveHS».«DivisionDimOneQuot».«det_fin_one» := P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionDimOneQuot_det_fin_one_4978b9db05fa
