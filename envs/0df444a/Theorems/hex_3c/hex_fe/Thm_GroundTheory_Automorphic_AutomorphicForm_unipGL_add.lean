-- Prove2me | Theorems.hex_3c.hex_fe.Thm_GroundTheory_Automorphic_AutomorphicForm_unipGL_add
-- name    : GroundTheory.Automorphic.AutomorphicForm.unipGL_add
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T12:19:04.051112+00:00
-- url     : https://prove2.me/theorems/3cfe3833-db60-50b4-bf88-966224065aa4
-- title:
--   Automorphic Form: unip GL add
-- statement:
--   The Automorphic Form construction uses the unip GL add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/ConstantTerm.lean#L69-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/ConstantTerm.lean#L69-L70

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
variable {n r : ℕ} {R : Type*} [CommRing R]

theorem GroundTheory.Automorphic.AutomorphicForm.unipGL_add (X Y : UPos n r → R) : unipGL (X + Y) = unipGL X * unipGL Y := by sorry
