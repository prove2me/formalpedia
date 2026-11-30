-- Prove2me | solution 1 for Formalism.CohomologicalDescent.Symmetrization.weight_content_eq_sum_roots
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T11:58:20.574974+00:00
-- url     : https://prove2.me/submissions/95efc6a3-ae20-4bb9-a11c-6646f91fc768

import Definitions.hex_27.hex_7d.Def_Formalism_PieriBlockIdeals_IntegralQuotient
import Definitions.hex_f7.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InnerProductFormulaField
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Theorems.hex_89.hex_99.Thm_Formalism_CohomologicalDescent_Symmetrization_weightOfMultiset_eq_sum_roots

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
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.Symmetrization
variable {R P : Type*} [DecidableEq R] [DecidableEq P]
namespace Formalism.CohomologicalDescent.Symmetrization
theorem _root_.solution {n : ℕ} (g : Fin n → R × P) : beta (cont g) = ∑ s, letterRoot (g s) := by
  change weightOfMultiset (Finset.univ.val.map g) = _
  rw [weightOfMultiset_eq_sum_roots, Multiset.map_map]
  rfl
end Formalism.CohomologicalDescent.Symmetrization
