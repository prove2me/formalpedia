-- Prove2me | solution 1 for Formalism.CohomologicalDescent.Symmetrization.coeff_zero_X_sub_C_mul_alt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T11:37:11.691419+00:00
-- url     : https://prove2.me/submissions/918cf204-0cf9-44db-8a80-8ceea6af4b6d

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
namespace Formalism.CohomologicalDescent.Symmetrization
theorem _root_.solution {A : Type*} [Ring A] (x0 : A) (q : A[X]) :
    ((X - C x0) * q).coeff 0 = -(x0 * q.coeff 0) := by
  rw [sub_mul, coeff_sub, coeff_X_mul_zero, coeff_C_mul, zero_sub]
end Formalism.CohomologicalDescent.Symmetrization
