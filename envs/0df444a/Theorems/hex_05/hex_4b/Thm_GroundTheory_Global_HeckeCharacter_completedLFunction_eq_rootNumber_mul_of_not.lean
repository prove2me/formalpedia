-- Prove2me | Theorems.hex_05.hex_4b.Thm_GroundTheory_Global_HeckeCharacter_completedLFunction_eq_rootNumber_mul_of_not
-- name    : GroundTheory.Global.HeckeCharacter.completedLFunction_eq_rootNumber_mul_of_not
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T20:40:11.094548+00:00
-- url     : https://prove2.me/theorems/054b1445-322e-5163-868e-cc77ebee0513
-- title:
--   Hecke Character: completed LFunction eq root Number mul of not
-- statement:
--   The Hecke Character construction uses the completed LFunction eq root Number mul of not property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/HeckeTheoremFE.lean#L86-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/HeckeTheoremFE.lean#L86-L90

import Mathlib
import Definitions.hex_13.hex_87.Def_GroundTheory_GlobalFields_TateThesis_HeckeTheoremTrivial
import Definitions.hex_31.hex_4c.Def_GroundTheory_GlobalFields_TateThesis_HeckeTheoremFE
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

theorem GroundTheory.Global.HeckeCharacter.completedLFunction_eq_rootNumber_mul_of_not
    (hχ : ¬ ∃ τ : ℝ, ∀ x : IdeleGroup K,
      (χ.toIdele x : ℂ) = ((ideleModule K x : ℝ) : ℂ) ^ ((τ : ℂ) * I)) (s : ℂ) :
    χ.completedLFunction s = χ.rootNumber * χ⁻¹.completedLFunction (1 - s) := by sorry
