-- Prove2me | Theorems.hex_29.hex_95.Thm_GroundTheory_Automorphic_AutomorphicForm_isAutomorphicForm_iff
-- name    : GroundTheory.Automorphic.AutomorphicForm.isAutomorphicForm_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T21:30:07.306036+00:00
-- url     : https://prove2.me/theorems/29952aa7-b6b4-51fb-86d2-7a66c4605ef4
-- title:
--   Automorphic Form: is Automorphic Form iff
-- statement:
--   The Automorphic Form construction uses the is Automorphic Form iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/SmoothKZ.lean#L75-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/SmoothKZ.lean#L75-L77

import Mathlib
import Definitions.hex_12.hex_f2.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_Translation
import Definitions.hex_70.hex_c3.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_SmoothKZ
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
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
open Reduction

theorem GroundTheory.Automorphic.AutomorphicForm.isAutomorphicForm_iff {φ : AdelicGLn.AdelicGL K n → ℂ} :
    IsAutomorphicForm φ ↔ IsSmoothKZ φ ∧ HasModerateGrowth φ := by sorry
