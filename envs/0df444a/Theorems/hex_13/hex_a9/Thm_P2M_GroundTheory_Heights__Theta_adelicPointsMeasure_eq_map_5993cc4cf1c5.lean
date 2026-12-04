-- Prove2me | Theorems.hex_13.hex_a9.Thm_P2M_GroundTheory_Heights__Theta_adelicPointsMeasure_eq_map_5993cc4cf1c5
-- name    : P2M_GroundTheory_Heights__Theta_adelicPointsMeasure_eq_map_5993cc4cf1c5
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:02:00.469019+00:00
-- url     : https://prove2.me/theorems/13a9d837-aefc-5858-aa35-ba03edd75f9e
-- title:
--   P2 M Ground Theory Heights  Theta adelic Points Measure eq map 5993cc4cf1c5: P2 M Ground Theory Heights  Theta adelic Points Measure eq map 5993cc4cf1c5
-- statement:
--   The P2 M Ground Theory Heights  Theta adelic Points Measure eq map 5993cc4cf1c5 construction uses the P2 M Ground Theory Heights  Theta adelic Points Measure eq map 5993cc4cf1c5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/AdelicFourier.lean#L76-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/AdelicFourier.lean#L76-L87

import Mathlib
import Definitions.hex_8a.hex_07.Def_GroundTheory_HeightsAndTheta_Theta_AdelicFourierCoord
import Definitions.hex_de.hex_84.Def_GroundTheory_GlobalFields_TateThesis_GaussianSchwartz
import Definitions.hex_89.hex_18.Def_GroundTheory_HeightsAndTheta_Theta_AdelicFourier
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm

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
  IsDedekindDomain MeasureTheory Measure Matrix Module TensorProduct
open scoped NumberField.AdeleRing ENNReal NNReal SchwartzMap Classical nonZeroDivisors
noncomputable section
set_option synthInstance.maxSize 1000
set_option linter.unusedSectionVars false
variable {K : Type*} [Field K] [NumberField K]
variable {X : Type*} [AddCommGroup X] [Module K X] [FiniteDimensional K X]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

theorem P2M_GroundTheory_Heights__Theta_adelicPointsMeasure_eq_map_5993cc4cf1c5 (b : Basis ι K X) :
    adelicPointsMeasure K X = (adeleMeasurePi K).map (adelicCoord b).symm := by sorry

alias «GroundTheory».«Heights₂».«Theta».«adelicPointsMeasure_eq_map» := P2M_GroundTheory_Heights__Theta_adelicPointsMeasure_eq_map_5993cc4cf1c5
