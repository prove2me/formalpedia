-- Prove2me | Theorems.hex_48.hex_83.Thm_GroundTheory_Automorphic_AutomorphicForm_unipGL_injective
-- name    : GroundTheory.Automorphic.AutomorphicForm.unipGL_injective
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T12:19:19.561165+00:00
-- url     : https://prove2.me/theorems/488300fc-9c6e-5f19-966a-263ce692baa6
-- title:
--   Automorphic Form: unip GL injective
-- statement:
--   The Automorphic Form construction uses the unip GL injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/ConstantTerm.lean#L74-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/ConstantTerm.lean#L74-L79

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

theorem GroundTheory.Automorphic.AutomorphicForm.unipGL_injective : Function.Injective (unipGL : (UPos n r → R) → GL (Fin n) R) := by sorry
