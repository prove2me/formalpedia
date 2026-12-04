-- Prove2me | Theorems.hex_3a.hex_20.Thm_GroundTheory_Global_HeckeCharacter_residue_one_sub_ne_zero
-- name    : GroundTheory.Global.HeckeCharacter.residue_one_sub_ne_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T22:59:36.576296+00:00
-- url     : https://prove2.me/theorems/3a204cbc-48a8-5669-85f1-5a7ecbe94f61
-- title:
--   Hecke Character: residue one sub ne zero
-- statement:
--   The Hecke Character construction uses the residue one sub ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/HeckeTheorem.lean#L102-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/HeckeTheorem.lean#L102-L109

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
variable {χ} {τ : ℝ}
  (hτ : ∀ x : IdeleGroup K, (χ.toIdele x : ℂ) = ((ideleModule K x : ℝ) : ℂ) ^ ((τ : ℂ) * I))
include hτ
omit hτ

theorem GroundTheory.Global.HeckeCharacter.residue_one_sub_ne_zero :
    ((normOneClassMeasure K univ).toReal : ℂ) * ((π : ℂ) ^ nrComplexPlaces K)⁻¹ *
      (χ.discrNormConductor : ℂ) ^ ((1 - (τ : ℂ) * I) / 2) *
        χ.fourierConst χ.conductorDifferentIdele ≠ 0 := by sorry
