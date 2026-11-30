-- Prove2me | solution 1 for Formalism.CohomologicalDescent.Symmetrization.contract_apply_eq_insertNth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T16:37:03.575998+00:00
-- url     : https://prove2.me/submissions/f0b9da40-ad86-4c08-a6fe-ac89ea68b890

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
open Polynomial
open Polynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.Symmetrization
variable {k R P M : Type*} [CommRing k] [AddCommGroup M] [Module k M] {n : ℕ}
namespace Formalism.CohomologicalDescent.Symmetrization
theorem _root_.solution (j : Fin (n + 1)) (v : R × P) (z : Tens R P M (n + 1)) (g) :
    contr k j v z g = z (j.insertNth v g) := rfl
end Formalism.CohomologicalDescent.Symmetrization
