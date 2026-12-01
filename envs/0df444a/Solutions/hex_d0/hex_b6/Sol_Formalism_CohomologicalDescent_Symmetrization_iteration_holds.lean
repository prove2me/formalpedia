-- Prove2me | solution 1 for Formalism.CohomologicalDescent.Symmetrization.iteration_holds
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-01T05:37:52.575158+00:00
-- url     : https://prove2.me/submissions/b7f6d5e6-3676-4d4d-a8b1-c42e7569fc32

import Definitions.hex_27.hex_7d.Def_Formalism_PieriBlockIdeals_IntegralQuotient
import Definitions.hex_f7.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InnerProductFormulaField
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Theorems.hex_b6.hex_4d.Thm_Formalism_CohomologicalDescent_Symmetrization_symMap_equivariant_holds
import Theorems.hex_87.hex_4f.Thm_Formalism_CohomologicalDescent_Symmetrization_lowering_operators_commute
import Theorems.hex_8d.hex_3a.Thm_Formalism_CohomologicalDescent_Symmetrization_one_step_invariance_holds
import Theorems.hex_5b.hex_e7.Thm_Formalism_CohomologicalDescent_Symmetrization_Iteration_of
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
theorem solution : Iteration := by
  first
  | exact (Formalism.CohomologicalDescent.Symmetrization.Iteration_of Formalism.CohomologicalDescent.Symmetrization.one_step_invariance_holds Formalism.CohomologicalDescent.Symmetrization.lowering_operators_commute Formalism.CohomologicalDescent.Symmetrization.symMap_equivariant_holds)
  | (intros; exact (Formalism.CohomologicalDescent.Symmetrization.Iteration_of Formalism.CohomologicalDescent.Symmetrization.one_step_invariance_holds Formalism.CohomologicalDescent.Symmetrization.lowering_operators_commute Formalism.CohomologicalDescent.Symmetrization.symMap_equivariant_holds))
  | (apply Formalism.CohomologicalDescent.Symmetrization.Iteration_of <;> first | assumption | infer_instance)
