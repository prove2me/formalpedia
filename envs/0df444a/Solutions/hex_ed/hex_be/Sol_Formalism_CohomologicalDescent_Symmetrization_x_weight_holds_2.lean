-- Prove2me | solution 2 for Formalism.CohomologicalDescent.Symmetrization.x_weight_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T15:20:51.282163+00:00
-- url     : https://prove2.me/submissions/5c319829-1f09-4bc7-95ea-decf4b01bdec

import Definitions.hex_27.hex_7d.Def_Formalism_PieriBlockIdeals_IntegralQuotient
import Definitions.hex_f7.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InnerProductFormulaField
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Theorems.hex_b4.hex_1d.Thm_Formalism_CohomologicalDescent_Symmetrization_jucysMurphy_apply
import Theorems.hex_39.hex_72.Thm_Formalism_CohomologicalDescent_Symmetrization_weight_content_update
import Theorems.hex_c2.hex_fc.Thm_Formalism_CohomologicalDescent_Symmetrization_weight_content_swap_invariant
import Theorems.hex_c9.hex_2f.Thm_Formalism_CohomologicalDescent_Symmetrization_gl_generator_shifts_weight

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
namespace Formalism.CohomologicalDescent.Symmetrization
theorem _root_.solution : XWeight := by
  intro k V P R _ _ _ _ _ _ _ S n ν j z hz g
  rw [jucysMurphy_apply, Submodule.coe_add, AddSubmonoidClass.coe_finsetSum, AddSubmonoidClass.coe_finsetSum]
  refine Submodule.add_mem _ (Submodule.sum_mem _ fun b' _ => ?_) (Submodule.sum_mem _ fun j' _ => ?_)
  · have h := gl_generator_shifts_weight S _ (Sum.inr b') (Sum.inr (g j).1) _ (hz (Function.update g j (b', (g j).2)))
    have e : ν + beta (cont (Function.update g j (b', (g j).2))) + Pi.single (Sum.inr b') 1 -
        Pi.single (Sum.inr (g j).1) 1 = ν + beta (cont g) := by
      rw [← weight_content_update g j b']; abel
    rw [e] at h
    exact h
  · have h := hz (fun s => ((g (Equiv.swap j' j s)).1, (g s).2))
    rw [weight_content_swap_invariant] at h
    exact h
end Formalism.CohomologicalDescent.Symmetrization
