-- Prove2me | solution 1 for Formalism.CohomologicalDescent.Symmetrization.permFirst_commute_onModule
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T11:37:37.846287+00:00
-- url     : https://prove2.me/submissions/0191582d-88c8-4cc3-b2a8-7b13b16823e9

import Definitions.hex_27.hex_7d.Def_Formalism_PieriBlockIdeals_IntegralQuotient
import Definitions.hex_f7.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InnerProductFormulaField
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization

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
namespace Formalism.CohomologicalDescent.Symmetrization
theorem _root_.solution (σ : Equiv.Perm (Fin n)) (T : Module.End k M) :
    Commute (permX k σ : Module.End k (Tens R P M n)) (onM k T) :=
  LinearMap.ext fun _ => funext fun _ => rfl
end Formalism.CohomologicalDescent.Symmetrization
