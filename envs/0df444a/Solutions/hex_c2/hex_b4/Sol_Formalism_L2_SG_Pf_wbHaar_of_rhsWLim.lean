-- Prove2me | solution 1 for Formalism.L2.SG.Pf.wbHaar_of_rhsWLim
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:49:51.528434+00:00
-- url     : https://prove2.me/submissions/51d15d82-9c99-48fc-b701-4d5a8a151e22

import Mathlib
import Definitions.hex_ac.hex_1b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstWbGlue
import Definitions.hex_84.hex_cb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstAll
import Theorems.hex_52.hex_03.Thm_Formalism_L2_SG_Pf_GE_gaugeShiftW
import Theorems.hex_b1.hex_1d.Thm_Formalism_L2_SG_Pf_GE_rhsWHaar
import Theorems.hex_ba.hex_81.Thm_Formalism_L2_SG_Pf_GE_wbHaar_of_rhsWHaar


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
open Formalism.L2.SG.Pf.BH Formalism.L2.SG.Pf.WB Formalism.L2.SG.Pf.GE
namespace Formalism.L2.SG.Pf
theorem _root_.solution (hL : RhsWLim) : WbHaar :=
  wbHaar_of_rhsWHaar rhsWHaar gaugeShiftW hL
end Formalism.L2.SG.Pf
