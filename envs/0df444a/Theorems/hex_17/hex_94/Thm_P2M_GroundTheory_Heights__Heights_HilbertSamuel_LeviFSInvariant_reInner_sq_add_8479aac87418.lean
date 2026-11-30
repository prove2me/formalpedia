-- Prove2me | Theorems.hex_17.hex_94.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LeviFSInvariant_reInner_sq_add_8479aac87418
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_LeviFSInvariant_reInner_sq_add_8479aac87418
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T11:54:06.408578+00:00
-- url     : https://prove2.me/theorems/1794fe8c-0216-5ebc-b3e4-4ccc610c7bf6
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Levi FSInvariant re Inner sq add 8479aac87418: P2 M Ground Theory Heights  Heights Hilbert Samuel Levi FSInvariant re Inner sq add 8479aac87418
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Levi FSInvariant re Inner sq add 8479aac87418 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Levi FSInvariant re Inner sq add 8479aac87418 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PLeviFSInvariant.lean#L116-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PLeviFSInvariant.lean#L116-L128

import Mathlib
import Definitions.hex_08.hex_f0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionNormSqLevi
import Definitions.hex_4e.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PLeviFSInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open ReciprocityTheory.ChartRestriction.G.Geo Filter Topology ComplexConjugate
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.LeviFSInvariant
variable {J : Type} [Fintype J]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_LeviFSInvariant_reInner_sq_add_8479aac87418 (a b : J → ℂ) :
    ((reInner a b ^ 2 + reInner a (Complex.I • b) ^ 2 : ℝ) : ℂ) = herm a b * herm b a := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«LeviFSInvariant».«reInner_sq_add» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_LeviFSInvariant_reInner_sq_add_8479aac87418
