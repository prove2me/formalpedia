-- Prove2me | Theorems.hex_3a.hex_29.Thm_P2M_GroundTheory_Heights__Heights_CP_fsNormPoly_monomial_sq_chartInv_b7c57963ac97
-- name    : P2M_GroundTheory_Heights__Heights_CP_fsNormPoly_monomial_sq_chartInv_b7c57963ac97
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:14:55.553129+00:00
-- url     : https://prove2.me/theorems/3a2907af-55a3-5406-82f3-1a411d2b5896
-- title:
--   P2 M Ground Theory Heights  Heights CP fs Norm Poly monomial sq chart Inv b7c57963ac97: P2 M Ground Theory Heights  Heights CP fs Norm Poly monomial sq chart Inv b7c57963ac97
-- statement:
--   The P2 M Ground Theory Heights  Heights CP fs Norm Poly monomial sq chart Inv b7c57963ac97 construction uses the P2 M Ground Theory Heights  Heights CP fs Norm Poly monomial sq chart Inv b7c57963ac97 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudy.lean#L223-L234
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudy.lean#L223-L234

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

theorem P2M_GroundTheory_Heights__Heights_CP_fsNormPoly_monomial_sq_chartInv_b7c57963ac97 (a : Fin (N + 1) →₀ ℕ) (z : Fin N → ℂ) :
    fsNormPoly a.degree (monomial a (1 : ℂ)) (chartInv 0 z) ^ 2 =
      (∏ j, ‖z j‖ ^ (2 * a j.succ)) / (1 + ∑ j, ‖z j‖ ^ 2) ^ a.degree := by sorry

alias «GroundTheory».«Heights₂».«Heights».«CP».«fsNormPoly_monomial_sq_chartInv» := P2M_GroundTheory_Heights__Heights_CP_fsNormPoly_monomial_sq_chartInv_b7c57963ac97
