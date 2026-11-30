-- Prove2me | Theorems.hex_43.hex_6f.Thm_P2M_GroundTheory_Heights__Heights_CP_fsNorm_restrictForm_mk_6f39a1786965
-- name    : P2M_GroundTheory_Heights__Heights_CP_fsNorm_restrictForm_mk_6f39a1786965
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T08:15:34.373085+00:00
-- url     : https://prove2.me/theorems/436f7ed0-f755-4332-b73d-d6a7e1976fd8
-- title:
--   P2 M Ground Theory Heights  Heights CP fs Norm restrict Form mk 6f39a1786965: P2 M Ground Theory Heights  Heights CP fs Norm restrict Form mk 6f39a1786965
-- statement:
--   The P2 M Ground Theory Heights  Heights CP fs Norm restrict Form mk 6f39a1786965 construction uses the P2 M Ground Theory Heights  Heights CP fs Norm restrict Form mk 6f39a1786965 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudyMetric.lean#L99-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudyMetric.lean#L99-L101

import Mathlib
import Definitions.hex_0f.hex_86.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyCharts
import Definitions.hex_14.hex_fa.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyMetric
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
open Topology Set
noncomputable section
variable {N : ℕ}
open GroundTheory.Heights₂.Heights.CP

theorem P2M_GroundTheory_Heights__Heights_CP_fsNorm_restrictForm_mk_6f39a1786965 (ℓ : (Fin (N + 1) → ℂ) →ₗ[ℂ] ℂ) (v : Fin (N + 1) → ℂ) (hv : v ≠ 0) :
    fsNorm (Projectivization.mk ℂ v hv) (restrictForm ℓ _) = ‖ℓ v‖ / norm2 v := by sorry

alias «GroundTheory».«Heights₂».«Heights».«CP».«fsNorm_restrictForm_mk» := P2M_GroundTheory_Heights__Heights_CP_fsNorm_restrictForm_mk_6f39a1786965
