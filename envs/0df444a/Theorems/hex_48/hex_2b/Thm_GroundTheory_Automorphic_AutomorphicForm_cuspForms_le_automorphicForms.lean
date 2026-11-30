-- Prove2me | Theorems.hex_48.hex_2b.Thm_GroundTheory_Automorphic_AutomorphicForm_cuspForms_le_automorphicForms
-- name    : GroundTheory.Automorphic.AutomorphicForm.cuspForms_le_automorphicForms
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T12:19:17.605477+00:00
-- url     : https://prove2.me/theorems/482b86b7-c6c1-5436-8c02-6b392ea90c6e
-- title:
--   Automorphic Form: cusp Forms le automorphic Forms
-- statement:
--   The Automorphic Form construction uses the cusp Forms le automorphic Forms property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/ConstantTerm.lean#L219-L220
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/ConstantTerm.lean#L219-L220

import Mathlib
import Definitions.hex_6f.hex_79.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_Uniform
import Definitions.hex_81.hex_78.Def_GroundTheory_GlobalFields_TateThesis_AdeleMeasure
import Definitions.hex_2d.hex_c1.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_ConstantTerm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set MeasureTheory
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.AutomorphicForm
set_option linter.unusedSectionVars false
variable {K : Type*} [Field K] [NumberField K] {n r : ℕ}
variable (K n r)
variable {K n r}

theorem GroundTheory.Automorphic.AutomorphicForm.cuspForms_le_automorphicForms : cuspForms K n ≤ automorphicForms K n := by sorry
