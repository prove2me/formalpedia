-- Prove2me | Theorems.hex_39.hex_ec.Thm_P2M_GroundTheory_Heights__Theta_finPartPi_mulVec_e149afe716de
-- name    : P2M_GroundTheory_Heights__Theta_finPartPi_mulVec_e149afe716de
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:02:03.291422+00:00
-- url     : https://prove2.me/theorems/39ec5851-73c1-526e-a6b7-fda961e61643
-- title:
--   P2 M Ground Theory Heights  Theta fin Part Pi mul Vec e149afe716de: P2 M Ground Theory Heights  Theta fin Part Pi mul Vec e149afe716de
-- statement:
--   The P2 M Ground Theory Heights  Theta fin Part Pi mul Vec e149afe716de construction uses the P2 M Ground Theory Heights  Theta fin Part Pi mul Vec e149afe716de property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/AdelicFourierCoord.lean#L108-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/AdelicFourierCoord.lean#L108-L114

import Mathlib
import Definitions.hex_96.hex_71.Def_CompanionTheory_AutomorphicTheory_UnitriangularMeasure_AdeleCoordinateMeasure_GJGlobalModulus
import Definitions.hex_f7.hex_a7.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalDefs
import Definitions.hex_8a.hex_07.Def_GroundTheory_HeightsAndTheta_Theta_AdelicFourierCoord
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Theta
open GroundTheory.Global GroundTheory.Automorphic.GJMatrix NumberField NumberField.mixedEmbedding
  IsDedekindDomain MeasureTheory Measure Matrix
open scoped NumberField.AdeleRing ENNReal NNReal SchwartzMap Classical
noncomputable section
set_option synthInstance.maxSize 1000
set_option linter.unusedSectionVars false
variable {K : Type*} [Field K] [NumberField K] {ι κ : Type*} [Fintype ι] [Fintype κ]
variable [DecidableEq ι] [DecidableEq κ]
variable (M : Matrix κ ι K) (N : Matrix ι κ K)

theorem P2M_GroundTheory_Heights__Theta_finPartPi_mulVec_e149afe716de (hNM : N * M = 1) (hMN : M * N = 1) (x : ι → 𝔸[K]) :
    finPartPi (M.map (algebraMap K 𝔸[K]) *ᵥ x) =
      mulVecHomeomorph M N 𝔸ᶠ[K] hNM hMN (finPartPi x) := by sorry

alias «GroundTheory».«Heights₂».«Theta».«finPartPi_mulVec» := P2M_GroundTheory_Heights__Theta_finPartPi_mulVec_e149afe716de
