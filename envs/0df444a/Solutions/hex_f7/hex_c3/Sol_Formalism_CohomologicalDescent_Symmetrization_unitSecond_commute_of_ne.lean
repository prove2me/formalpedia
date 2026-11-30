-- Prove2me | solution 1 for Formalism.CohomologicalDescent.Symmetrization.unitSecond_commute_of_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T11:37:28.300247+00:00
-- url     : https://prove2.me/submissions/624ac261-77ef-4c99-9199-0e0e1fe13f0c

import Definitions.hex_27.hex_7d.Def_Formalism_PieriBlockIdeals_IntegralQuotient
import Definitions.hex_f7.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InnerProductFormulaField
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Theorems.hex_c4.hex_e0.Thm_Formalism_CohomologicalDescent_Symmetrization_unitOnTensor_apply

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
namespace Formalism.CohomologicalDescent.Symmetrization
theorem _root_.solution {i j : Fin n} (h : i ≠ j) (a b c d : R) :
    Commute (unitY k i a b : Module.End k (Tens R P M n)) (unitY k j c d) := by
  refine LinearMap.ext fun z => funext fun g => ?_
  simp only [Module.End.mul_apply, unitOnTensor_apply, Function.update_of_ne h, Function.update_of_ne h.symm]
  rw [Function.update_comm h]
  split_ifs <;> rfl
end Formalism.CohomologicalDescent.Symmetrization
