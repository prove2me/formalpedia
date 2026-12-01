-- Prove2me | solution 1 for Formalism.CohomologicalDescent.Symmetrization.x_weight_holds
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-01T05:44:52.345449+00:00
-- url     : https://prove2.me/submissions/38f39b58-bf95-4627-b94d-df42adabba1a

import Definitions.hex_27.hex_7d.Def_Formalism_PieriBlockIdeals_IntegralQuotient
import Definitions.hex_f7.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InnerProductFormulaField
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Theorems.hex_c9.hex_2f.Thm_Formalism_CohomologicalDescent_Symmetrization_gl_generator_shifts_weight
import Theorems.hex_39.hex_72.Thm_Formalism_CohomologicalDescent_Symmetrization_weight_content_update
import Theorems.hex_c2.hex_fc.Thm_Formalism_CohomologicalDescent_Symmetrization_weight_content_swap_invariant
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

theorem solution : XWeight := by
  intro k V P R _ _ _ _ _ _ _ S n ν j z hz g
  simp only [xJM, Om, LinearMap.add_apply, LinearMap.sum_apply, Pi.add_apply, Finset.sum_apply,
    Module.End.mul_apply, unitY, LinearMap.pi_apply, onM, Submodule.coe_add, Submodule.coe_sum]
  refine add_mem (Submodule.sum_mem _ fun b _ => Submodule.sum_mem _ fun b' _ => ?_)
    (Submodule.sum_mem _ fun j' _ => ?_)
  · split_ifs with hb
    · have hu := hz (Function.update g j (b', (g j).2))
      have h2 := gl_generator_shifts_weight S _ (Sum.inr b') (Sum.inr b) _ hu
      have hw := weight_content_update g j b'
      rw [hb] at hw
      have he : ν + beta (cont (Function.update g j (b', (g j).2))) + Pi.single (Sum.inr b') 1 -
          Pi.single (Sum.inr b) 1 = ν + beta (cont g) := by rw [← hw]; abel
      rw [he] at h2
      exact h2
    · simp
  · have := hz (fun s => ((g (Equiv.swap j' j s)).1, (g s).2))
    rw [weight_content_swap_invariant] at this
    exact this

