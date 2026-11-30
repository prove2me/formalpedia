-- Prove2me | Theorems.hex_2e.hex_84.Thm_GroundTheory_Automorphic_AutomorphicForm_uActionKZ_finRepKZ
-- name    : GroundTheory.Automorphic.AutomorphicForm.uActionKZ_finRepKZ
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T21:44:00.786295+00:00
-- url     : https://prove2.me/theorems/2e84d3ab-eb15-52dc-9384-8b2a54d7f6c6
-- title:
--   Automorphic Form: u Action KZ fin Rep KZ
-- statement:
--   The Automorphic Form construction uses the u Action KZ fin Rep KZ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/GKStructure.lean#L123-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/GKStructure.lean#L123-L127

import Mathlib
import Definitions.hex_70.hex_c3.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_SmoothKZ
import Definitions.hex_23.hex_b4.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStructure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.AutomorphicForm
set_option linter.unusedSectionVars false
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
open Reduction

theorem GroundTheory.Automorphic.AutomorphicForm.uActionKZ_finRepKZ (u : UEnv K n) (h : AdelicGLn.FiniteAdelicGL K n) (φ : smoothKZ K n) :
    uActionKZ K n u (finRepKZ K n h φ) = finRepKZ K n h (uActionKZ K n u φ) := by sorry
