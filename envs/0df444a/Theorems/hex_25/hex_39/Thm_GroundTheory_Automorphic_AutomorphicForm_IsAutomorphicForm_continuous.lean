-- Prove2me | Theorems.hex_25.hex_39.Thm_GroundTheory_Automorphic_AutomorphicForm_IsAutomorphicForm_continuous
-- name    : GroundTheory.Automorphic.AutomorphicForm.IsAutomorphicForm.continuous
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:16:18.162788+00:00
-- url     : https://prove2.me/theorems/2539cf4c-f39e-5338-9b68-c488ba6f06b2
-- title:
--   Is Automorphic Form: continuous
-- statement:
--   The Is Automorphic Form construction uses the continuous property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/Uniform.lean#L220-L222
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/Uniform.lean#L220-L222

import Mathlib
import Definitions.hex_aa.hex_79.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_HasModerateGrowthZero
import Definitions.hex_6f.hex_79.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_Uniform
import Theorems.hex_8e.hex_80.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_IsTestFunction_continuous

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

theorem GroundTheory.Automorphic.AutomorphicForm.IsAutomorphicForm.continuous {φ : AdelicGLn.AdelicGL K n → ℂ} (hφ : IsAutomorphicForm φ) :
    Continuous φ := by sorry
