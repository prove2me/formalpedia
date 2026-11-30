-- Prove2me | Theorems.hex_19.hex_c8.Thm_P2M_GroundTheory_Heights__Heights_CP_chernCoeff_apply_d58b00a60436
-- name    : P2M_GroundTheory_Heights__Heights_CP_chernCoeff_apply_d58b00a60436
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T08:27:06.614943+00:00
-- url     : https://prove2.me/theorems/19c84220-55f4-5629-ab58-b906625bcf53
-- title:
--   P2 M Ground Theory Heights  Heights CP chern Coeff apply d58b00a60436: P2 M Ground Theory Heights  Heights CP chern Coeff apply d58b00a60436
-- statement:
--   The P2 M Ground Theory Heights  Heights CP chern Coeff apply d58b00a60436 construction uses the P2 M Ground Theory Heights  Heights CP chern Coeff apply d58b00a60436 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudyChern.lean#L105-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudyChern.lean#L105-L139

import Mathlib
import Definitions.hex_14.hex_fa.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyMetric
import Definitions.hex_c4.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyChern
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
open scoped ContDiff ComplexConjugate Matrix ComplexOrder
open Topology Set
noncomputable section
variable {N : ℕ}
open GroundTheory.Heights₂.Heights.CP

theorem P2M_GroundTheory_Heights__Heights_CP_chernCoeff_apply_d58b00a60436 (i : Fin (N + 1)) (z : Fin N → ℂ) (j k : Fin N) :
    chernCoeff i z j k = ((1 / (2 * Real.pi * (1 + normSqSum z)) : ℝ) : ℂ) *
      ((1 : Matrix (Fin N) (Fin N) ℂ) j k -
        (((1 + normSqSum z)⁻¹ : ℝ) : ℂ) * (conj (z j) * z k)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«CP».«chernCoeff_apply» := P2M_GroundTheory_Heights__Heights_CP_chernCoeff_apply_d58b00a60436
