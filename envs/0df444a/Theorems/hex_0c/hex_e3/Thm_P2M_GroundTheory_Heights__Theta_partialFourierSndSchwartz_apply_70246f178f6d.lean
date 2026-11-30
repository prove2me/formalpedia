-- Prove2me | Theorems.hex_0c.hex_e3.Thm_P2M_GroundTheory_Heights__Theta_partialFourierSndSchwartz_apply_70246f178f6d
-- name    : P2M_GroundTheory_Heights__Theta_partialFourierSndSchwartz_apply_70246f178f6d
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T02:23:37.221988+00:00
-- url     : https://prove2.me/theorems/0ce39fdf-3c4d-4596-8743-0cc7ce8fd926
-- title:
--   P2 M Ground Theory Heights  Theta partial Fourier Snd Schwartz apply 70246f178f6d: P2 M Ground Theory Heights  Theta partial Fourier Snd Schwartz apply 70246f178f6d
-- statement:
--   The P2 M Ground Theory Heights  Theta partial Fourier Snd Schwartz apply 70246f178f6d construction uses the P2 M Ground Theory Heights  Theta partial Fourier Snd Schwartz apply 70246f178f6d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/Weil/PartialFourierSchwartz.lean#L304-L306
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/Weil/PartialFourierSchwartz.lean#L304-L306

import Mathlib
import Definitions.hex_7d.hex_75.Def_GroundTheory_HeightsAndTheta_Theta_Weil_PartialFourierSchwartz
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Theta
open MeasureTheory SchwartzMap Real Complex Filter Topology
open scoped FourierTransform ContDiff
noncomputable section
set_option linter.unusedSectionVars false
variable {V₁ : Type} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] {ι : Type} [Fintype ι]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem P2M_GroundTheory_Heights__Theta_partialFourierSndSchwartz_apply_70246f178f6d (F : 𝓢(V₁ × (EuclideanSpace ℝ ι), E)) (x : V₁) (w : (EuclideanSpace ℝ ι)) :
    partialFourierSndSchwartz F (x, w) = ∫ v, 𝐞 (-inner ℝ v w) • F (x, v) := by sorry

alias «GroundTheory».«Heights₂».«Theta».«partialFourierSndSchwartz_apply» := P2M_GroundTheory_Heights__Theta_partialFourierSndSchwartz_apply_70246f178f6d
