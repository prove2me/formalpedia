-- Prove2me | solution 1 for Formalism.L2.SG.Pf.MassDataX.stRed_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:56:32.901619+00:00
-- url     : https://prove2.me/submissions/e2cff2cf-54a1-4d8b-971a-1cfad620ec85

import Definitions.hex_24.hex_f4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_LocOpenHolds
import Definitions.hex_48.hex_0d.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_MassDataIndices
import Definitions.hex_c8.hex_db.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MassDataXRed
import Theorems.hex_c7.hex_fa.Thm_MassDataIdxSteps_embP_holds
import Theorems.hex_31.hex_93.Thm_MassDataIdxSteps_stRed_of_embP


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
theorem _root_.solution {D : D7} (X : HidaSetting D) (p : TypX X) : MassDataIdxSteps.StRed X p :=
  MassDataIdxSteps.stRed_of_embP X p (MassDataIdxSteps.embP_holds X p)
end Formalism.L2.SG.Pf.MassDataX
