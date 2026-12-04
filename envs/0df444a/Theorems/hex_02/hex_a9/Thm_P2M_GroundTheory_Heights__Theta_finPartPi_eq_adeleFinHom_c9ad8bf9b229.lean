-- Prove2me | Theorems.hex_02.hex_a9.Thm_P2M_GroundTheory_Heights__Theta_finPartPi_eq_adeleFinHom_c9ad8bf9b229
-- name    : P2M_GroundTheory_Heights__Theta_finPartPi_eq_adeleFinHom_c9ad8bf9b229
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T14:20:47.824494+00:00
-- url     : https://prove2.me/theorems/02a98053-9565-5982-9275-3811325aaade
-- title:
--   P2 M Ground Theory Heights  Theta fin Part Pi eq adele Fin Hom c9ad8bf9b229: P2 M Ground Theory Heights  Theta fin Part Pi eq adele Fin Hom c9ad8bf9b229
-- statement:
--   The P2 M Ground Theory Heights  Theta fin Part Pi eq adele Fin Hom c9ad8bf9b229 construction uses the P2 M Ground Theory Heights  Theta fin Part Pi eq adele Fin Hom c9ad8bf9b229 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/AdelicFourierCoord.lean#L46-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/AdelicFourierCoord.lean#L46-L46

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
omit [Fintype ι]

theorem P2M_GroundTheory_Heights__Theta_finPartPi_eq_adeleFinHom_c9ad8bf9b229 (x : ι → 𝔸[K]) : finPartPi x = fun i ↦ adeleFinHom (x i) := by sorry

alias «GroundTheory».«Heights₂».«Theta».«finPartPi_eq_adeleFinHom» := P2M_GroundTheory_Heights__Theta_finPartPi_eq_adeleFinHom_c9ad8bf9b229
