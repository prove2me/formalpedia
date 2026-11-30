-- Prove2me | solution 1 for Formalism.CohomologicalDescent.Symmetrization.permSecond_mul_jucysMurphy
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:16:33.334143+00:00
-- url     : https://prove2.me/submissions/5b5449bf-eb51-4257-9426-25d11b1bbe78

import Definitions.hex_27.hex_7d.Def_Formalism_PieriBlockIdeals_IntegralQuotient
import Definitions.hex_f7.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InnerProductFormulaField
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Theorems.hex_11.hex_62.Thm_Formalism_CohomologicalDescent_Symmetrization_permSecond_mul_positionCasimir
import Theorems.hex_b7.hex_bb.Thm_Formalism_CohomologicalDescent_Symmetrization_permOnTensor_mul_swap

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
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.Symmetrization
variable (k : Type*) {R P M : Type*} [CommRing k] [AddCommGroup M] [Module k M] {n : ℕ}
variable [DecidableEq R] [DecidableEq P]
variable [Fintype R]
namespace Formalism.CohomologicalDescent.Symmetrization
theorem _root_.solution (EM : R → R → Module.End k M) (σ : Equiv.Perm (Fin n)) (j : Fin n) :
    (permY k σ * xJM k EM j : Module.End k (Tens R P M n)) =
      (Om k EM (σ j) + ∑ j' ∈ Finset.univ.filter (· < j), permY k (Equiv.swap (σ j') (σ j))) * permY k σ := by
  rw [xJM, mul_add, add_mul, permSecond_mul_positionCasimir, Finset.mul_sum, Finset.sum_mul]
  congr 1
  exact Finset.sum_congr rfl fun j' _ => permOnTensor_mul_swap k σ j' j
end Formalism.CohomologicalDescent.Symmetrization
