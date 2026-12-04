-- Prove2me | solution 1 for Formalism.L2.SG.Pf.ooLintSumC_outright
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T01:07:33.865728+00:00
-- url     : https://prove2.me/submissions/9b6c2a15-728f-40d3-912d-c132d5636f06

import Definitions.hex_55.hex_bc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SlabFinal
import Definitions.hex_f6.hex_ff.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SlabMajPtPf
import Definitions.hex_71.hex_78.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SlabCountPfFinal
import Definitions.hex_19.hex_db.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SlabClosed
import Theorems.hex_86.hex_a8.Thm_Formalism_L2_SG_Pf_SlabCount_countC_holds
import Theorems.hex_a3.hex_5e.Thm_Formalism_L2_SG_Pf_SlabMajPt_pointwise_majorant_by_columns
import Theorems.hex_6a.hex_5e.Thm_Formalism_L2_SG_Pf_ooLintSumC_holds_slab


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
namespace Formalism.L2.SG.Pf
theorem _root_.solution : OOLintSumC :=
  ooLintSumC_holds_slab Formalism.L2.SG.Pf.SlabMajPt.pointwise_majorant_by_columns Formalism.L2.SG.Pf.SlabCount.countC_holds
end Formalism.L2.SG.Pf
