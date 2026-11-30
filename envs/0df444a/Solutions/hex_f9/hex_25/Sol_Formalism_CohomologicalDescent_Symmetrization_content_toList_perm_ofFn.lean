-- Prove2me | solution 1 for Formalism.CohomologicalDescent.Symmetrization.content_toList_perm_ofFn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T16:37:00.592691+00:00
-- url     : https://prove2.me/submissions/99c4bcc5-adb3-48ce-8c61-47d0e8c56ae3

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
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.Symmetrization
namespace Formalism.CohomologicalDescent.Symmetrization
theorem _root_.solution {ι : Type*} {n : ℕ} (g : Fin n → ι) : (cont g).1.toList.Perm (List.ofFn g) := by
  rw [← Multiset.coe_eq_coe, Multiset.coe_toList]
  simp [cont]
end Formalism.CohomologicalDescent.Symmetrization
