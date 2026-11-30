-- Prove2me | Theorems.hex_0a.hex_72.Thm_Formalism_CohomologicalDescent_LP_lpc_Dpart_comm_eps
-- name    : Formalism.CohomologicalDescent.LP.lpc_Dpart_comm_eps
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T11:33:11.258947+00:00
-- url     : https://prove2.me/theorems/0a72cbd1-1ed0-55b7-9091-75c9bc402184
-- title:
--   LP: lpc Dpart comm eps
-- statement:
--   The LP construction uses the lpc Dpart comm eps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/LpcDpartCommEps.lean#L85-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/LpcDpartCommEps.lean#L85-L97

import Definitions.hex_44.hex_46.Def_Formalism_PieriBlockIdeals_StatementLP
import Definitions.hex_f0.hex_bc.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_BinaryFormsExample
import Definitions.hex_a1.hex_6b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_LpcDpartCommEps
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

theorem Formalism.CohomologicalDescent.LP.lpc_Dpart_comm_eps (EM : R → R → Module.End K M) (i j : ℕ) (hij : i ≤ j) (a b c d : R) :
    Commute (Dpart K EM i a b : Module.End K (Tens R P M n)) (epsY K n j c d) := by sorry
