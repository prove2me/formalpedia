-- Prove2me | Theorems.hex_13.hex_51.Thm_P2M_GroundTheory_Heights__Heights_CP_eq_zero_of_fsNormPoly_809c0680887a
-- name    : P2M_GroundTheory_Heights__Heights_CP_eq_zero_of_fsNormPoly_809c0680887a
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:14:59.332308+00:00
-- url     : https://prove2.me/theorems/1351231e-9a52-54fe-9701-ce938c9d3c9c
-- title:
--   P2 M Ground Theory Heights  Heights CP eq zero of fs Norm Poly 809c0680887a: P2 M Ground Theory Heights  Heights CP eq zero of fs Norm Poly 809c0680887a
-- statement:
--   The P2 M Ground Theory Heights  Heights CP eq zero of fs Norm Poly 809c0680887a construction uses the P2 M Ground Theory Heights  Heights CP eq zero of fs Norm Poly 809c0680887a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudy.lean#L169-L186
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudy.lean#L169-L186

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

theorem P2M_GroundTheory_Heights__Heights_CP_eq_zero_of_fsNormPoly_809c0680887a {n : ℕ} {P : MvPolynomial (Fin (N + 1)) ℂ} (hP : P.IsHomogeneous n)
    (h : ∀ x : CP N, fsNormPoly n P x = 0) : P = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«CP».«eq_zero_of_fsNormPoly» := P2M_GroundTheory_Heights__Heights_CP_eq_zero_of_fsNormPoly_809c0680887a
