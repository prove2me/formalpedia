-- Prove2me | Theorems.hex_01.hex_cb.Thm_GroundTheory_Automorphic_AutomorphicForm_diagonal_unipGL
-- name    : GroundTheory.Automorphic.AutomorphicForm.diagonal_unipGL
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T12:19:02.517011+00:00
-- url     : https://prove2.me/theorems/01cb00f9-f660-55f0-b4c7-e1cde1b555da
-- title:
--   Automorphic Form: diagonal unip GL
-- statement:
--   The Automorphic Form construction uses the diagonal unip GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/ConstantTerm.lean#L85-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/ConstantTerm.lean#L85-L90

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

theorem GroundTheory.Automorphic.AutomorphicForm.diagonal_unipGL (ξ : UPos n r → K) :
    AdelicGLn.diagonal K n (unipGL ξ) = unipGL (fun p => algebraMap K 𝔸[K] (ξ p)) := by sorry
