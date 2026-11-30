-- Prove2me | solution 1 for Formalism.MainNotions.Ext.addIntG_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:00:14.67723+00:00
-- url     : https://prove2.me/submissions/181aa344-319e-4665-8963-14fca332e63a

import Definitions.hex_3b.hex_7d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_ModelShortOf
import Definitions.hex_71.hex_36.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_BiaddOfCube
import Definitions.hex_9b.hex_da.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_AddIntG
import Mathlib
import Definitions.hex_93.hex_88.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FunctionalEquationSeries_CoeffZLMono
import Definitions.hex_12.hex_bf.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_FormalGroupLawFirstHalfHolds
import Theorems.hex_99.hex_5a.Thm_additive_integral_generation


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.Ext
namespace Formalism.MainNotions.Ext
theorem _root_.solution : AddIntG := fun p _ g hOk =>
  additive_integral_generation p g.W g.wq g.ex hOk.1.1 hOk.1.2.1 hOk.1.2.2.1 hOk.1.2.2.2.1 hOk.1.2.2.2.2.1 hOk.2.1 hOk.2.2.1 hOk.2.2.2
end Formalism.MainNotions.Ext
