-- Prove2me | Theorems.hex_3d.hex_aa.Thm_P2M_GroundTheory_Heights__Theta_integrable_partialFourierPi_slice_7ca7bffcc119
-- name    : P2M_GroundTheory_Heights__Theta_integrable_partialFourierPi_slice_7ca7bffcc119
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:01:01.083083+00:00
-- url     : https://prove2.me/theorems/3daabd90-f0d5-5660-a73e-3c8986453de4
-- title:
--   P2 M Ground Theory Heights  Theta integrable partial Fourier Pi slice 7ca7bffcc119: P2 M Ground Theory Heights  Theta integrable partial Fourier Pi slice 7ca7bffcc119
-- statement:
--   The P2 M Ground Theory Heights  Theta integrable partial Fourier Pi slice 7ca7bffcc119 construction uses the P2 M Ground Theory Heights  Theta integrable partial Fourier Pi slice 7ca7bffcc119 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/Weil/PartialFourierAdelicPi.lean#L127-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/Weil/PartialFourierAdelicPi.lean#L127-L130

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

theorem P2M_GroundTheory_Heights__Theta_integrable_partialFourierPi_slice_7ca7bffcc119 {F : ((ι ⊕ κ) → 𝔸[K]) → ℂ}
    (hF : F ∈ schwartzBruhatPi K (ι ⊕ κ)) (a : ι → 𝔸[K]) :
    Integrable (fun y : κ → 𝔸[K] ↦ F (Sum.elim a y)) (adeleMeasurePi K) := by sorry

alias «GroundTheory».«Heights₂».«Theta».«integrable_partialFourierPi_slice» := P2M_GroundTheory_Heights__Theta_integrable_partialFourierPi_slice_7ca7bffcc119
