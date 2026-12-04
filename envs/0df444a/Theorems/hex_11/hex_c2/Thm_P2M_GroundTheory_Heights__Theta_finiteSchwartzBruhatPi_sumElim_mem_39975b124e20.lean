-- Prove2me | Theorems.hex_11.hex_c2.Thm_P2M_GroundTheory_Heights__Theta_finiteSchwartzBruhatPi_sumElim_mem_39975b124e20
-- name    : P2M_GroundTheory_Heights__Theta_finiteSchwartzBruhatPi_sumElim_mem_39975b124e20
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T22:54:22.201478+00:00
-- url     : https://prove2.me/theorems/11c29feb-7e7b-5626-9e48-5b4378dbb9f7
-- title:
--   P2 M Ground Theory Heights  Theta finite Schwartz Bruhat Pi sum Elim mem 39975b124e20: P2 M Ground Theory Heights  Theta finite Schwartz Bruhat Pi sum Elim mem 39975b124e20
-- statement:
--   The P2 M Ground Theory Heights  Theta finite Schwartz Bruhat Pi sum Elim mem 39975b124e20 construction uses the P2 M Ground Theory Heights  Theta finite Schwartz Bruhat Pi sum Elim mem 39975b124e20 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/Weil/PartialFourierCoordinates.lean#L60-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/Weil/PartialFourierCoordinates.lean#L60-L74

import Mathlib
import Definitions.hex_59.hex_16.Def_GroundTheory_HeightsAndTheta_Theta_Weil_PartialFourierTheta
import Definitions.hex_89.hex_18.Def_GroundTheory_HeightsAndTheta_Theta_AdelicFourier
import Definitions.hex_5e.hex_83.Def_GroundTheory_HeightsAndTheta_Theta_Weil_PartialFourierCoordinates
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
  TensorProduct Module
open scoped NumberField.AdeleRing SchwartzMap
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical
variable {K : Type*} [Field K] [NumberField K]
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem P2M_GroundTheory_Heights__Theta_finiteSchwartzBruhatPi_sumElim_mem_39975b124e20 {g : ((ι ⊕ κ) → 𝔸ᶠ[K]) → ℂ} (hg : g ∈ finiteSchwartzBruhatPi K)
    (c : ι → 𝔸ᶠ[K]) : (fun v : κ → 𝔸ᶠ[K] ↦ g (Sum.elim c v)) ∈ finiteSchwartzBruhatPi K := by sorry

alias «GroundTheory».«Heights₂».«Theta».«finiteSchwartzBruhatPi_sumElim_mem» := P2M_GroundTheory_Heights__Theta_finiteSchwartzBruhatPi_sumElim_mem_39975b124e20
