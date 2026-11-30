-- Prove2me | solution 1 for Formalism.L2.SG.Pf.jacGauge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T21:40:56.609461+00:00
-- url     : https://prove2.me/submissions/17c12c44-39af-405f-9df4-c8a83ae93dab

import Mathlib
import Definitions.hex_20.hex_05.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_BruhatHaarProved
import Definitions.hex_ce.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstFinal
import Theorems.hex_74.hex_b8.Thm_P2M_Formalism_L2_SG_Pf_WB_rhsWLim__eafb051629d9
import Theorems.hex_6f.hex_bf.Thm_Formalism_L2_SG_Pf_jacGauge_of_rhsW


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
variable [Fact Formalism.L2.SG.Pf.WB.RhsWLim]
namespace Formalism.L2.SG.Pf
theorem _root_.solution : JacGauge := jacGauge_of_rhsW WB.rhsWLim'
end Formalism.L2.SG.Pf
