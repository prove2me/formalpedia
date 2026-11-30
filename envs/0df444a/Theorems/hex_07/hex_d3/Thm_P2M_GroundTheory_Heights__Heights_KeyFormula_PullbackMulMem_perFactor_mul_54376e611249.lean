-- Prove2me | Theorems.hex_07.hex_d3.Thm_P2M_GroundTheory_Heights__Heights_KeyFormula_PullbackMulMem_perFactor_mul_54376e611249
-- name    : P2M_GroundTheory_Heights__Heights_KeyFormula_PullbackMulMem_perFactor_mul_54376e611249
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T11:41:50.766766+00:00
-- url     : https://prove2.me/theorems/07d312b0-6511-5634-baad-d7fc13849c23
-- title:
--   P2 M Ground Theory Heights  Heights Key Formula Pullback Mul Mem per Factor mul 54376e611249: P2 M Ground Theory Heights  Heights Key Formula Pullback Mul Mem per Factor mul 54376e611249
-- statement:
--   The P2 M Ground Theory Heights  Heights Key Formula Pullback Mul Mem per Factor mul 54376e611249 construction uses the P2 M Ground Theory Heights  Heights Key Formula Pullback Mul Mem per Factor mul 54376e611249 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PPullbackMulMem.lean#L38-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PPullbackMulMem.lean#L38-L46

import Mathlib
import Definitions.hex_98.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_TorsionAverage
import Definitions.hex_ed.hex_45.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PPullbackMulMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.KeyFormula
open Complex Matrix Real
noncomputable section
open GroundTheory.Heights₂.Heights.KeyFormula.PullbackMulMem

theorem P2M_GroundTheory_Heights__Heights_KeyFormula_PullbackMulMem_perFactor_mul_54376e611249 {g : ℕ} (c : HalfChar g) (N m : ℕ) (v : Fin g → ℤ) :
    perFactor c N (fun i => (m : ℤ) * v i) = perFactor c (N * m ^ 2) v := by sorry

alias «GroundTheory».«Heights₂».«Heights».«KeyFormula».«PullbackMulMem».«perFactor_mul» := P2M_GroundTheory_Heights__Heights_KeyFormula_PullbackMulMem_perFactor_mul_54376e611249
