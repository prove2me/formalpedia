-- Prove2me | solution 1 for GroundTheory.Automorphic.AutomorphicForm.finiteDimensional_archKSpan
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T09:38:49.82366+00:00
-- url     : https://prove2.me/submissions/036f25d2-fe42-4d28-931f-3de04d15292d

import Mathlib
import Definitions.hex_23.hex_b4.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStructure
import Definitions.hex_1d.hex_0f.Def_GroundTheory_AutomorphicForms_GKModules_Casimir
import Definitions.hex_8e.hex_42.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_DcAevalIntertwineAlt
import Definitions.hex_ba.hex_d0.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableLaplacian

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
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
open Reduction
variable (φ : archSmooth K n)
namespace GroundTheory.Automorphic.AutomorphicForm
theorem _root_.solution (hK : IsKFinite (φ : AdelicGLn.AdelicGL K n → ℂ)) :
    FiniteDimensional ℂ (archKSpan φ) := by
  set Wf := Submodule.span ℂ (range fun k : (maxCompact : Subgroup (AdelicGLn.AdelicGL K n)) =>
    rightTranslate (k : AdelicGLn.AdelicGL K n) (φ : AdelicGLn.AdelicGL K n → ℂ))
  have : FiniteDimensional ℂ Wf := hK
  have hW : ∀ w : archKSpan φ, ((w : archSmooth K n) : AdelicGLn.AdelicGL K n → ℂ) ∈ Wf := by
    rintro ⟨w, hw⟩
    refine Submodule.span_induction
      (p := fun w _ => ((w : archSmooth K n) : AdelicGLn.AdelicGL K n → ℂ) ∈ Wf) ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨k, rfl⟩
      exact Submodule.subset_span ⟨⟨infEmb K n k, k.2⟩, rfl⟩
    · exact Wf.zero_mem
    · intro x y _ _ hx hy
      exact Wf.add_mem hx hy
    · intro c x _ hx
      exact Wf.smul_mem c hx
  refine FiniteDimensional.of_injective
    (((archSmooth K n).subtype ∘ₗ (archKSpan φ).subtype).codRestrict Wf hW) ?_
  intro x y hxy
  have := congrArg Subtype.val hxy
  exact Subtype.ext (Subtype.ext this)
end GroundTheory.Automorphic.AutomorphicForm
