-- Prove2me | Theorems.hex_22.hex_30.Thm_P2M_GroundTheory_Heights__Theta_partialFourierPi_mem_79f3dd99f5d8
-- name    : P2M_GroundTheory_Heights__Theta_partialFourierPi_mem_79f3dd99f5d8
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:00:59.178009+00:00
-- url     : https://prove2.me/theorems/2230d7f0-da6f-561a-925d-7228bf9a9a1d
-- title:
--   P2 M Ground Theory Heights  Theta partial Fourier Pi mem 79f3dd99f5d8: P2 M Ground Theory Heights  Theta partial Fourier Pi mem 79f3dd99f5d8
-- statement:
--   The P2 M Ground Theory Heights  Theta partial Fourier Pi mem 79f3dd99f5d8 construction uses the P2 M Ground Theory Heights  Theta partial Fourier Pi mem 79f3dd99f5d8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/Weil/PartialFourierAdelicPi.lean#L132-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/Weil/PartialFourierAdelicPi.lean#L132-L157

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

theorem P2M_GroundTheory_Heights__Theta_partialFourierPi_mem_79f3dd99f5d8 {F : ((ι ⊕ κ) → 𝔸[K]) → ℂ} (hF : F ∈ schwartzBruhatPi K (ι ⊕ κ)) :
    partialFourierPi F ∈ schwartzBruhatPi K (ι ⊕ κ) := by sorry

alias «GroundTheory».«Heights₂».«Theta».«partialFourierPi_mem» := P2M_GroundTheory_Heights__Theta_partialFourierPi_mem_79f3dd99f5d8
