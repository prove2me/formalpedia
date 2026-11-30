-- Prove2me | solution 1 for Formalism.CohomologicalDescent.Symmetrization.toSym_apply_sum_fiber
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T05:59:52.02588+00:00
-- url     : https://prove2.me/submissions/2463a1eb-6210-4bff-b347-7dba40ef1bff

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
open Polynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.Symmetrization
variable {k R P M : Type*} [CommRing k] [AddCommGroup M] [Module k M] [DecidableEq R] [DecidableEq P] [Fintype R]
  [Fintype P] {n : ℕ}
namespace Formalism.CohomologicalDescent.Symmetrization
theorem _root_.solution (z : Tens R P M n) (m : Sym (R × P) n) :
    toSym k z m = ∑ g ∈ Finset.univ.filter (fun g : Fin n → R × P => cont g = m), z g := by
  unfold toSym
  simp [LinearMap.pi_apply, LinearMap.sum_apply]
end Formalism.CohomologicalDescent.Symmetrization
