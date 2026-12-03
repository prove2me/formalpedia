-- Prove2me | solution 1 for Formalism.L2.SG.Pf.MassDataX.stImA_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T05:29:03.898418+00:00
-- url     : https://prove2.me/submissions/9521fa79-cdcb-4956-9a04-3e455bb981e0

import Definitions.hex_24.hex_f4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_LocOpenHolds
import Definitions.hex_48.hex_0d.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_MassDataIndices
import Definitions.hex_c8.hex_db.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MassDataXRed
import Theorems.hex_38.hex_47.Thm_MassDataIdxSteps_reduction_image_every_place
import Theorems.hex_72.hex_47.Thm_MassDataIdxSteps_stImA_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.MassDataX
open Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge Formalism.L2.SG.TypedSets
namespace Formalism.L2.SG.Pf.MassDataX
theorem _root_.solution {D : D7} (X : HidaSetting D) (hb : AdBridgeIso X.B.I) (p : TypX X) :
    MassDataIdxSteps.StImA X hb p :=
  MassDataIdxSteps.stImA_of X hb p (MassDataIdxSteps.reduction_image_every_place X hb p)
end Formalism.L2.SG.Pf.MassDataX
