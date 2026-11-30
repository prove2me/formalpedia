-- Prove2me | Theorems.hex_3b.hex_2c.Thm_P2M_GroundTheory_Heights__Heights_KeyFormula_PullbackMulMem_autFactor_mul_f672f4d0f67d
-- name    : P2M_GroundTheory_Heights__Heights_KeyFormula_PullbackMulMem_autFactor_mul_f672f4d0f67d
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T11:41:30.979172+00:00
-- url     : https://prove2.me/theorems/3b2cb538-c569-589f-8ab4-f4787a704637
-- title:
--   P2 M Ground Theory Heights  Heights Key Formula Pullback Mul Mem aut Factor mul f672f4d0f67d: P2 M Ground Theory Heights  Heights Key Formula Pullback Mul Mem aut Factor mul f672f4d0f67d
-- statement:
--   The P2 M Ground Theory Heights  Heights Key Formula Pullback Mul Mem aut Factor mul f672f4d0f67d construction uses the P2 M Ground Theory Heights  Heights Key Formula Pullback Mul Mem aut Factor mul f672f4d0f67d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PPullbackMulMem.lean#L48-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PPullbackMulMem.lean#L48-L59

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

theorem P2M_GroundTheory_Heights__Heights_KeyFormula_PullbackMulMem_autFactor_mul_f672f4d0f67d {g : ℕ} (P : SiegelPt g) (c : HalfChar g) (N m : ℕ) (u : Fin g → ℤ)
    (z : Fin g → ℂ) :
    autFactor P c N (fun i => (m : ℤ) * u i) ((m : ℂ) • z) = autFactor P c (N * m ^ 2) u z := by sorry

alias «GroundTheory».«Heights₂».«Heights».«KeyFormula».«PullbackMulMem».«autFactor_mul» := P2M_GroundTheory_Heights__Heights_KeyFormula_PullbackMulMem_autFactor_mul_f672f4d0f67d
