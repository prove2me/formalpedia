-- Prove2me | solution 1 for Cmp6.acris_log_teichmuller_epsilon
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T04:26:33.731476+00:00
-- url     : https://prove2.me/submissions/5a8356c7-f90b-4cd3-8f8d-0a23ae1c333c

import Mathlib
import Definitions.hex_4b.hex_1a.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_TeichmullerLogarithm_ZeroEquivLogTerm
import Definitions.hex_c4.hex_7a.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_PrimitiveEpsilon_UntiltEpsilonEqOne
import Definitions.hex_62.hex_9a.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_TeichmullerLogarithm_LogEps
import Theorems.hex_dd.hex_ca.Thm_Cmp6_cA_logTeich_eps


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory.PAdicHodge
open Cmp6
variable (l : ℕ) [Fact l.Prime]
namespace Cmp6
theorem _root_.solution : cA l (Reformulated.AutPerF.Acris.logTeich (eps0 l)) = Formalism.Per6.tA l :=
  cA_logTeich_eps l (untilt_epsilon_eq_one l)
end Cmp6
