-- Prove2me | solution 1 for Formalism.CohomologicalDescent.Symmetrization.evalAtCentral_C
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T16:34:35.686282+00:00
-- url     : https://prove2.me/submissions/b5413db8-6331-453b-a07d-a62c25c79f64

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
variable [DecidableEq R] [DecidableEq P]
variable [Fintype R]
namespace Formalism.CohomologicalDescent.Symmetrization
theorem _root_.solution (t : k) (T : Module.End k (Tens R P M n)) : evalAtCentral k t (C T) = T := by
  simp [evalAtCentral]
end Formalism.CohomologicalDescent.Symmetrization
