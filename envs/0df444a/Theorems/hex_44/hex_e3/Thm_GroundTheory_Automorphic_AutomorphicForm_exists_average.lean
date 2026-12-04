-- Prove2me | Theorems.hex_44.hex_e3.Thm_GroundTheory_Automorphic_AutomorphicForm_exists_average
-- name    : GroundTheory.Automorphic.AutomorphicForm.exists_average
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T09:45:09.372512+00:00
-- url     : https://prove2.me/theorems/44e3d51b-b89c-520d-9129-3d7c1f062958
-- title:
--   Automorphic Form: exists average
-- statement:
--   The Automorphic Form construction uses the exists average property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/TensorProductTheorem/CentralCuspSplit.lean#L94-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/TensorProductTheorem/CentralCuspSplit.lean#L94-L146

import Mathlib
import Definitions.hex_52.hex_e7.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_CentralCusp
import Definitions.hex_5f.hex_86.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_PeterssonComplement
import Definitions.hex_97.hex_96.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableCartan
import Definitions.hex_7b.hex_9a.Def_GroundTheory_AutomorphicForms_UnitaryAdmissible_CuspCentral
import Definitions.hex_e9.hex_3d.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_CentralCuspSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.AutomorphicForm
open NumberField MeasureTheory Filter Topology CuspidalSpectrum Polynomial UnitaryAdmissible
set_option linter.unusedSectionVars false
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem GroundTheory.Automorphic.AutomorphicForm.exists_average {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ι : cuspForms K n →ₗ[ℂ] H)
    (hι : ∀ g, ∀ a ∈ centralCuspForms K n, ∀ b ∈ centralCuspForms K n,
      inner ℂ (ι (finRepCusp K n g a)) (ι (finRepCusp K n g b)) = inner ℂ (ι a) (ι b))
    (U : Submodule ℂ (cuspForms K n)) (hU : U ≤ centralCuspForms K n)
    (hUτ : ∀ g, ∀ φ ∈ U, finRepCusp K n g φ ∈ U) (U₀ : OpenSubgroup (AdelicGLn.FiniteAdelicGL K n))
    (hU₀ : (U₀ : Set (AdelicGLn.FiniteAdelicGL K n)) ⊆ AdelicGLn.integralFiniteGL K n)
    {u : cuspForms K n} (hu : u ∈ U) :
    ∃ e ∈ U, (∀ h ∈ U₀, finRepCusp K n h e = e) ∧
      ∀ w ∈ centralCuspForms K n, (∀ h ∈ U₀, finRepCusp K n h w = w) →
        inner ℂ (ι u) (ι w) = inner ℂ (ι e) (ι w) := by sorry
