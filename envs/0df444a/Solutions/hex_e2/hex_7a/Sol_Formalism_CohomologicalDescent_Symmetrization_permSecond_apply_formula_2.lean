-- Prove2me | solution 2 for Formalism.CohomologicalDescent.Symmetrization.permSecond_apply_formula
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:01:23.158618+00:00
-- url     : https://prove2.me/submissions/92554661-92da-436d-88d3-0385993ce570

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
theorem solution (σ : Equiv.Perm (Fin n)) (z : Tens R P M n) (g) :
    permY k σ z g = z (fun s => ((g (σ s)).1, (g s).2)) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
