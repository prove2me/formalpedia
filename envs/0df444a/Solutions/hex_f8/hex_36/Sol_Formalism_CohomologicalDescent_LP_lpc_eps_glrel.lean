-- Prove2me | solution 1 for Formalism.CohomologicalDescent.LP.lpc_eps_glrel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T16:34:52.158356+00:00
-- url     : https://prove2.me/submissions/9e086edd-c55e-449a-a08f-29dc276a49e0

import Definitions.hex_44.hex_46.Def_Formalism_PieriBlockIdeals_StatementLP
import Definitions.hex_f0.hex_bc.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_BinaryFormsExample
import Definitions.hex_a1.hex_6b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_LpcDpartCommEps
import Theorems.hex_b6.hex_0d.Thm_Formalism_CohomologicalDescent_LP_lpc_eps_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.LP
open Formalism.CohomologicalDescent.Symmetrization Formalism.CohomologicalDescent.BinaryFormsExample
variable (K : Type*) {R P M : Type*} [CommRing K] [AddCommGroup M] [Module K M] [DecidableEq R] [DecidableEq P] {n : ℕ}
namespace Formalism.CohomologicalDescent.LP
theorem _root_.solution (j : ℕ) : GlRel (epsY K n j : R → R → Module.End K (Tens R P M n)) := by
  intro a b c d
  rw [lpc_eps_mul, lpc_eps_mul]
end Formalism.CohomologicalDescent.LP
