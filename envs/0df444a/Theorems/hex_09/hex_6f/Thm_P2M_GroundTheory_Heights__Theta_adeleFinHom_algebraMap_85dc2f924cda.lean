-- Prove2me | Theorems.hex_09.hex_6f.Thm_P2M_GroundTheory_Heights__Theta_adeleFinHom_algebraMap_85dc2f924cda
-- name    : P2M_GroundTheory_Heights__Theta_adeleFinHom_algebraMap_85dc2f924cda
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:01:50.233663+00:00
-- url     : https://prove2.me/theorems/096f2fb2-c5c2-54ed-86dc-8046b8c52ec6
-- title:
--   P2 M Ground Theory Heights  Theta adele Fin Hom algebra Map 85dc2f924cda: P2 M Ground Theory Heights  Theta adele Fin Hom algebra Map 85dc2f924cda
-- statement:
--   The P2 M Ground Theory Heights  Theta adele Fin Hom algebra Map 85dc2f924cda construction uses the P2 M Ground Theory Heights  Theta adele Fin Hom algebra Map 85dc2f924cda property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/AdelicFourierCoord.lean#L53-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/AdelicFourierCoord.lean#L53-L56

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

theorem P2M_GroundTheory_Heights__Theta_adeleFinHom_algebraMap_85dc2f924cda (k : K) :
    adeleFinHom (algebraMap K 𝔸[K] k) = algebraMap K 𝔸ᶠ[K] k := by sorry

alias «GroundTheory».«Heights₂».«Theta».«adeleFinHom_algebraMap» := P2M_GroundTheory_Heights__Theta_adeleFinHom_algebraMap_85dc2f924cda
