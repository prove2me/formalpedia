-- Prove2me | Theorems.hex_01.hex_39.Thm_P2M_GroundTheory_Heights__Heights_CP_eval_linearPoly_2b22d5e0786f
-- name    : P2M_GroundTheory_Heights__Heights_CP_eval_linearPoly_2b22d5e0786f
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:14:56.543607+00:00
-- url     : https://prove2.me/theorems/01391fce-2b77-53c9-9fe5-b92885669a34
-- title:
--   P2 M Ground Theory Heights  Heights CP eval linear Poly 2b22d5e0786f: P2 M Ground Theory Heights  Heights CP eval linear Poly 2b22d5e0786f
-- statement:
--   The P2 M Ground Theory Heights  Heights CP eval linear Poly 2b22d5e0786f construction uses the P2 M Ground Theory Heights  Heights CP eval linear Poly 2b22d5e0786f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudy.lean#L97-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudy.lean#L97-L105

import Mathlib
import Definitions.hex_cb.hex_c4.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyIntegral
import Definitions.hex_c4.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyChern
import Definitions.hex_63.hex_9d.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudy
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open scoped LinearAlgebra.Projectivization ContDiff
open MeasureTheory Topology Set MvPolynomial
noncomputable section
variable {N : ℕ}
open GroundTheory.Heights₂.Heights.CP

theorem P2M_GroundTheory_Heights__Heights_CP_eval_linearPoly_2b22d5e0786f (ℓ : (Fin (N + 1) → ℂ) →ₗ[ℂ] ℂ) (v : Fin (N + 1) → ℂ) :
    eval v (linearPoly ℓ) = ℓ v := by sorry

alias «GroundTheory».«Heights₂».«Heights».«CP».«eval_linearPoly» := P2M_GroundTheory_Heights__Heights_CP_eval_linearPoly_2b22d5e0786f
