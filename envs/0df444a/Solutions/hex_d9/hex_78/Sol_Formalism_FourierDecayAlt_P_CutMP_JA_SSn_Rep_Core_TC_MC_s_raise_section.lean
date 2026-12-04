-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.MC.s_raise_section
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T20:18:44.917168+00:00
-- url     : https://prove2.me/submissions/78b57384-e2dc-4652-b462-7c489afcf4c6

import Definitions.hex_1f.hex_96.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LineScalingNorm_CrossSectionAtPoint
import Definitions.hex_26.hex_49.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LineScalingNorm_LineMove
import Definitions.hex_33.hex_b8.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SRaiseSNorm
import Theorems.hex_af.hex_c0.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_TC_MC_SR_cross_section_at_point
import Theorems.hex_1c.hex_96.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_TC_MC_SR_line_move_formula
import Theorems.hex_32.hex_16.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_TC_MC_SR_sRaise_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SSn Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.MC
namespace Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.MC
theorem _root_.solution : SRaise := SR.sRaise_of SR.cross_section_at_point SR.line_move_formula
end Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.MC
