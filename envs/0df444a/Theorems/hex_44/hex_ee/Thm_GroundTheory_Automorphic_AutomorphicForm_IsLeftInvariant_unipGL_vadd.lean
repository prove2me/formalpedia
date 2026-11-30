-- Prove2me | Theorems.hex_44.hex_ee.Thm_GroundTheory_Automorphic_AutomorphicForm_IsLeftInvariant_unipGL_vadd
-- name    : GroundTheory.Automorphic.AutomorphicForm.IsLeftInvariant.unipGL_vadd
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T12:19:19.522324+00:00
-- url     : https://prove2.me/theorems/44ee6d0b-76a0-5b14-ac47-35ee15b5f79c
-- title:
--   Is Left Invariant: unip GL vadd
-- statement:
--   The Is Left Invariant construction uses the unip GL vadd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/ConstantTerm.lean#L162-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/ConstantTerm.lean#L162-L167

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

theorem GroundTheory.Automorphic.AutomorphicForm.IsLeftInvariant.unipGL_vadd {φ : AdelicGLn.AdelicGL K n → ℂ} (hφ : IsLeftInvariant φ)
    (g : AdelicGLn.AdelicGL K n) (ξ : unipLattice K n r) (X : UPos n r → 𝔸[K]) :
    φ (unipGL (ξ +ᵥ X) * g) = φ (unipGL X * g) := by sorry
