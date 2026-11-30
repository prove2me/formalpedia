-- Prove2me | solution 1 for Formalism.CohomologicalDescent.Symmetrization.gl_generator_shifts_weight
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T11:44:45.481913+00:00
-- url     : https://prove2.me/submissions/6cab651c-7400-42fa-bd38-16f8d772ae28

import Definitions.hex_27.hex_7d.Def_Formalism_PieriBlockIdeals_IntegralQuotient
import Definitions.hex_f7.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InnerProductFormulaField
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Theorems.hex_f8.hex_51.Thm_Formalism_CohomologicalDescent_Symmetrization_mem_weightSpace_iff_alt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open Polynomial
open Polynomial
open Polynomial
open Polynomial
open Polynomial
open Polynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.Symmetrization
variable {k V P R : Type*} [CommRing k] [AddCommGroup V] [Module k V] [DecidableEq P] [DecidableEq R]
namespace Formalism.CohomologicalDescent.Symmetrization
theorem _root_.solution (S : HidaSetting k V P R) (κ : P ⊕ R → ℤ) (a' b' : P ⊕ R) (u : V) (hu : u ∈ S.wt κ) :
    S.E a' b' u ∈ S.wt (κ + Pi.single a' 1 - Pi.single b' 1) := by
  rw [mem_weightSpace_iff_alt] at hu ⊢
  intro a
  have h := congrArg (fun T : Module.End k V => T u) (S.comm a a a' b')
  simp only [LinearMap.sub_apply, Module.End.mul_apply] at h
  rw [hu a, map_smul] at h
  have key : S.E a a (S.E a' b' u) = (κ a : k) • S.E a' b' u +
      ((if a = a' then S.E a b' else 0 : Module.End k V) u - (if b' = a then S.E a' a else 0 : Module.End k V) u) := by
    rw [← h]; abel
  rw [key]
  by_cases h1 : a = a' <;> by_cases h2 : a = b'
  · subst h1; subst h2; simp
  · subst h1
    have h2' : ¬ b' = a := fun e => h2 e.symm
    simp [h2, h2', add_smul]
  · subst h2
    simp [h1, sub_eq_add_neg, add_smul]
  · have h2' : ¬ b' = a := fun e => h2 e.symm
    simp [h1, h2, h2']
end Formalism.CohomologicalDescent.Symmetrization
