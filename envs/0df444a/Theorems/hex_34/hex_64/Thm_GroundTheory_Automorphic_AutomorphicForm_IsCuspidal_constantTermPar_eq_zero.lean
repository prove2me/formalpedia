-- Prove2me | Theorems.hex_34.hex_64.Thm_GroundTheory_Automorphic_AutomorphicForm_IsCuspidal_constantTermPar_eq_zero
-- name    : GroundTheory.Automorphic.AutomorphicForm.IsCuspidal.constantTermPar_eq_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T12:26:00.667426+00:00
-- url     : https://prove2.me/theorems/3464fbd8-c0be-50e3-9067-1fb6f2707b33
-- title:
--   Is Cuspidal: constant Term Par eq zero
-- statement:
--   The Is Cuspidal construction uses the constant Term Par eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/GKStableParabolic.lean#L267-L310
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/GKStableParabolic.lean#L267-L310

import Mathlib
import Definitions.hex_2d.hex_c1.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_ConstantTerm
import Definitions.hex_2f.hex_14.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableParabolic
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
variable {K : Type*} [Field K] [NumberField K] {n : ℕ} {S : Finset ℕ}

theorem GroundTheory.Automorphic.AutomorphicForm.IsCuspidal.constantTermPar_eq_zero {φ : AdelicGLn.AdelicGL K n → ℂ} (hφc : Continuous φ)
    (hφ : IsCuspidal φ) {S : Finset ℕ} (hS : ∃ s ∈ S, 0 < s ∧ s < n)
    (g : AdelicGLn.AdelicGL K n) : constantTermPar S φ g = 0 := by sorry
