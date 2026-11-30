-- Prove2me | solution 1 for Formalism.L2.SG.Pf.jacGauge_of_sandwich_gaugeMeasure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:54:25.658197+00:00
-- url     : https://prove2.me/submissions/93531ee9-19cc-4f2c-baaf-65635cf7fd47

import Mathlib
import Definitions.hex_ac.hex_1b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstWbGlue
import Definitions.hex_84.hex_cb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstAll
import Theorems.hex_6c.hex_8c.Thm_Formalism_L2_SG_Pf_bruhatHaar_of_sandwich_volLim
import Theorems.hex_c2.hex_b4.Thm_Formalism_L2_SG_Pf_wbHaar_of_rhsWLim
import Theorems.hex_3b.hex_88.Thm_Formalism_L2_SG_Pf_gaugeExists_of_sandwich_rhsWLim
import Theorems.hex_23.hex_38.Thm_Formalism_L2_SG_Pf_Jac_jacGauge_of
import Theorems.hex_47.hex_aa.Thm_Formalism_L2_SG_Pf_jacGauge_of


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
theorem _root_.solution (hS : Sandwich) (hV : VolLim) (hU : ExistsGaugeMeasureForEachRank) (hL : RhsWLim) : JacGauge :=
  jacGauge_of (bruhatHaar_of_sandwich_volLim hS hV) (wbHaar_of_rhsWLim hL) (gaugeExists_of_sandwich_rhsWLim hS hV hU hL)
end Formalism.L2.SG.Pf
