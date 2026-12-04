-- Prove2me | Theorems.hex_1f.hex_c3.Thm_GroundTheory_Global_HeckeCharacter_differentiableOn_continuedLFunction_of_forall
-- name    : GroundTheory.Global.HeckeCharacter.differentiableOn_continuedLFunction_of_forall
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T22:57:40.944518+00:00
-- url     : https://prove2.me/theorems/1fc362f3-5dc8-52e4-8d8f-ba3f09c86375
-- title:
--   Hecke Character: differentiable On continued LFunction of forall
-- statement:
--   The Hecke Character construction uses the differentiable On continued LFunction of forall property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/AnalyticClassNumber/HeckeContinued.lean#L106-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/AnalyticClassNumber/HeckeContinued.lean#L106-L115

import Mathlib
import Definitions.hex_23.hex_7a.Def_GroundTheory_GlobalFields_TateThesis_HeckeTheorem
import Definitions.hex_72.hex_2f.Def_GroundTheory_GlobalFields_TateThesis_Nonvanishing
import Definitions.hex_c1.hex_fd.Def_GroundTheory_GlobalFields_AnalyticClassNumber_HeckeContinued
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open NumberField InfinitePlace IsDedekindDomain MeasureTheory Complex Topology Filter Set
open scoped NumberField.AdeleRing ComplexConjugate Real
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup
open GroundTheory.Global.HeckeCharacter
variable (χ : HeckeCharacter K)
variable {χ} {τ : ℝ}
  (hτ : ∀ x : IdeleGroup K, (χ.toIdele x : ℂ) = ((ideleModule K x : ℝ) : ℂ) ^ ((τ : ℂ) * I))
include hτ

theorem GroundTheory.Global.HeckeCharacter.differentiableOn_continuedLFunction_of_forall :
    DifferentiableOn ℂ χ.continuedLFunction {1 - (τ : ℂ) * I}ᶜ := by sorry
