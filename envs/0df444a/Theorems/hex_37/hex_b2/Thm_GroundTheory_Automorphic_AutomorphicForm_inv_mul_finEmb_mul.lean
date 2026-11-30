-- Prove2me | Theorems.hex_37.hex_b2.Thm_GroundTheory_Automorphic_AutomorphicForm_inv_mul_finEmb_mul
-- name    : GroundTheory.Automorphic.AutomorphicForm.inv_mul_finEmb_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T10:19:14.319286+00:00
-- url     : https://prove2.me/theorems/37b2248a-d54d-5ffc-9a0e-ebbc29e92050
-- title:
--   Automorphic Form: inv mul fin Emb mul
-- statement:
--   The Automorphic Form construction uses the inv mul fin Emb mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/Uniform.lean#L59-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/Uniform.lean#L59-L63

import Mathlib
import Definitions.hex_aa.hex_79.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_HasModerateGrowthZero
import Definitions.hex_6f.hex_79.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_Uniform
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

theorem GroundTheory.Automorphic.AutomorphicForm.inv_mul_finEmb_mul (k : AdelicGLn.AdelicGL K n) (y : AdelicGLn.FiniteAdelicGL K n) :
    k⁻¹ * finEmb K n y * k = finEmb K n ((finPart k)⁻¹ * y * finPart k) := by sorry
