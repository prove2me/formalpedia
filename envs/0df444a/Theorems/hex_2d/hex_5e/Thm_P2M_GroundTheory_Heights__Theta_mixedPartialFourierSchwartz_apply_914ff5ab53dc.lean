-- Prove2me | Theorems.hex_2d.hex_5e.Thm_P2M_GroundTheory_Heights__Theta_mixedPartialFourierSchwartz_apply_914ff5ab53dc
-- name    : P2M_GroundTheory_Heights__Theta_mixedPartialFourierSchwartz_apply_914ff5ab53dc
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:03:08.026678+00:00
-- url     : https://prove2.me/theorems/2d5ea6ea-09d1-5438-92e8-3b52c677ff95
-- title:
--   P2 M Ground Theory Heights  Theta mixed Partial Fourier Schwartz apply 914ff5ab53dc: P2 M Ground Theory Heights  Theta mixed Partial Fourier Schwartz apply 914ff5ab53dc
-- statement:
--   The P2 M Ground Theory Heights  Theta mixed Partial Fourier Schwartz apply 914ff5ab53dc construction uses the P2 M Ground Theory Heights  Theta mixed Partial Fourier Schwartz apply 914ff5ab53dc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/Weil/PartialFourierAdelicPi.lean#L45-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/Weil/PartialFourierAdelicPi.lean#L45-L49

import Mathlib
import Definitions.hex_7d.hex_75.Def_GroundTheory_HeightsAndTheta_Theta_Weil_PartialFourierSchwartz
import Definitions.hex_5e.hex_83.Def_GroundTheory_HeightsAndTheta_Theta_Weil_PartialFourierCoordinates
import Definitions.hex_54.hex_87.Def_GroundTheory_HeightsAndTheta_Theta_Weil_PartialFourierAdelicPi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Theta
open GroundTheory.Global GroundTheory.Automorphic.GJMatrix NumberField NumberField.mixedEmbedding MeasureTheory
  Module
open scoped NumberField.AdeleRing SchwartzMap FourierTransform Classical
noncomputable section
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [NumberField K] {ι κ : Type} [Fintype ι] [Fintype κ]

theorem P2M_GroundTheory_Heights__Theta_mixedPartialFourierSchwartz_apply_914ff5ab53dc (φ : 𝓢((ι ⊕ κ) → mixedSpace K, ℂ)) :
    ⇑(mixedPartialFourierSchwartz φ) = mixedPartialFourier (φ : ((ι ⊕ κ) → mixedSpace K) → ℂ) := by sorry

alias «GroundTheory».«Heights₂».«Theta».«mixedPartialFourierSchwartz_apply» := P2M_GroundTheory_Heights__Theta_mixedPartialFourierSchwartz_apply_914ff5ab53dc
