-- Prove2me | solution 2 for Formalism.CohomologicalDescent.Symmetrization.coeff_zero_X_sub_C_mul_alt
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:48:40.219843+00:00
-- url     : https://prove2.me/submissions/6bf835c9-eaf5-40db-b6d1-9a7e5e1cbfab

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
open Polynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.Symmetrization
theorem solution {A : Type*} [Ring A] (x0 : A) (q : A[X]) :
    ((X - C x0) * q).coeff 0 = -(x0 * q.coeff 0) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
