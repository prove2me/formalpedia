-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.HostFieldFacts.roots
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T00:06:44.032202+00:00
-- url     : https://prove2.me/submissions/8d4eafe0-a505-4230-8046-7115a01f8824

import Definitions.hex_1b.hex_04.Def_Formalism_PeriodIntegrals_EtaHostFacts
import Definitions.hex_fd.hex_53.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HostFieldFacts_HostFieldFacts

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.FrobeniusOrbits Formalism.TwoAdicCyclotomicDecomposition
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.HostFieldFacts
namespace PI.UnitaryGroupMassFormula.HostFieldFacts
theorem _root_.solution : PI.EtaHostFacts.Roots := by
  intro R H z hz
  exact H.der.norm_mu z hz
end PI.UnitaryGroupMassFormula.HostFieldFacts
