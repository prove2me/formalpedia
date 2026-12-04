-- Prove2me | solution 2 for Formalism.CohomologicalDescent.Symmetrization.iteration_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T20:52:09.656951+00:00
-- url     : https://prove2.me/submissions/5ccada48-c8cc-406f-aff0-2ac8ecde1ac4

import Definitions.hex_27.hex_7d.Def_Formalism_PieriBlockIdeals_IntegralQuotient
import Definitions.hex_f7.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InnerProductFormulaField
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Theorems.hex_b6.hex_4d.Thm_Formalism_CohomologicalDescent_Symmetrization_symMap_equivariant_holds
import Theorems.hex_8d.hex_3a.Thm_Formalism_CohomologicalDescent_Symmetrization_one_step_invariance_holds
import Theorems.hex_5b.hex_e7.Thm_Formalism_CohomologicalDescent_Symmetrization_Iteration_of
import Theorems.hex_87.hex_4f.Thm_Formalism_CohomologicalDescent_Symmetrization_lowering_operators_commute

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
open Polynomial
open Polynomial
open Polynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.Symmetrization
namespace Formalism.CohomologicalDescent.Symmetrization
theorem _root_.solution : Iteration := Iteration_of one_step_invariance_holds lowering_operators_commute symMap_equivariant_holds
end Formalism.CohomologicalDescent.Symmetrization
