-- Prove2me | solution 1 for Formalism.CohomologicalDescent.Symmetrization.commute_coeff_of_commute_C
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T16:36:43.647399+00:00
-- url     : https://prove2.me/submissions/3624fb46-eb51-4e8e-973b-3da0d1e00fae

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
theorem _root_.solution {A : Type*} [Ring A] (s : A) (p : A[X]) (h : Commute (C s) p) (a : ℕ) :
    Commute s (p.coeff a) := by
  have := congrArg (fun q : A[X] => q.coeff a) h.eq
  simp only [coeff_C_mul, coeff_mul_C] at this
  exact this
end Formalism.CohomologicalDescent.Symmetrization
