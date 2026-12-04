-- Prove2me | Theorems.hex_41.hex_b6.Thm_GroundTheory_Global_HeckeCharacter_tendsto_const_mul_cpow_half
-- name    : GroundTheory.Global.HeckeCharacter.tendsto_const_mul_cpow_half
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T21:30:16.460471+00:00
-- url     : https://prove2.me/theorems/41b66d38-96d4-5198-9411-179b57fb2fdf
-- title:
--   Hecke Character: tendsto const mul cpow half
-- statement:
--   The Hecke Character construction uses the tendsto const mul cpow half property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/HeckeTheorem.lean#L55-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/HeckeTheorem.lean#L55-L60

import Mathlib
import Definitions.hex_31.hex_4c.Def_GroundTheory_GlobalFields_TateThesis_HeckeTheoremFE
import Definitions.hex_23.hex_7a.Def_GroundTheory_GlobalFields_TateThesis_HeckeTheorem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField InfinitePlace IsDedekindDomain MeasureTheory Complex Topology Filter Set
open scoped NumberField.AdeleRing ComplexConjugate Real
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup
open GroundTheory.Global.HeckeCharacter
variable (χ : HeckeCharacter K)

theorem GroundTheory.Global.HeckeCharacter.tendsto_const_mul_cpow_half (c : ℂ) :
    Tendsto (fun s : ℂ ↦ ((π : ℂ) ^ nrComplexPlaces K)⁻¹ * (χ.discrNormConductor : ℂ) ^ (s / 2))
      (𝓝[≠] c) (𝓝 (((π : ℂ) ^ nrComplexPlaces K)⁻¹ * (χ.discrNormConductor : ℂ) ^ (c / 2))) := by sorry
