-- Prove2me | Theorems.hex_13.hex_07.Thm_P2M_GroundTheory_Heights__Theta_finitePartialFourier_mem_bb4cf494d24d
-- name    : P2M_GroundTheory_Heights__Theta_finitePartialFourier_mem_bb4cf494d24d
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:02:43.985801+00:00
-- url     : https://prove2.me/theorems/1307d881-d2e2-5318-9658-edf5ab0cbdae
-- title:
--   P2 M Ground Theory Heights  Theta finite Partial Fourier mem bb4cf494d24d: P2 M Ground Theory Heights  Theta finite Partial Fourier mem bb4cf494d24d
-- statement:
--   The P2 M Ground Theory Heights  Theta finite Partial Fourier mem bb4cf494d24d construction uses the P2 M Ground Theory Heights  Theta finite Partial Fourier mem bb4cf494d24d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/Weil/PartialFourierAdelicPi.lean#L81-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/Weil/PartialFourierAdelicPi.lean#L81-L104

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

theorem P2M_GroundTheory_Heights__Theta_finitePartialFourier_mem_bb4cf494d24d {g : ((ι ⊕ κ) → 𝔸ᶠ[K]) → ℂ} (hg : g ∈ finiteSchwartzBruhatPi K) :
    finitePartialFourier g ∈ finiteSchwartzBruhatPi K := by sorry

alias «GroundTheory».«Heights₂».«Theta».«finitePartialFourier_mem» := P2M_GroundTheory_Heights__Theta_finitePartialFourier_mem_bb4cf494d24d
