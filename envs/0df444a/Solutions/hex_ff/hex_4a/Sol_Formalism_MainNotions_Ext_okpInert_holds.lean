-- Prove2me | solution 1 for Formalism.MainNotions.Ext.okpInert_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T20:30:03.968463+00:00
-- url     : https://prove2.me/submissions/c3cfb9e5-610a-4583-9ce2-a7213c0eadc1

import Definitions.hex_58.hex_4f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_OkpInertOf
import Definitions.hex_88.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_StmtEndIntWOfOkp
import Definitions.hex_73.hex_34.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_OkpInert
import Definitions.hex_5c.hex_b3.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_InertPrime
import Definitions.hex_69.hex_ff.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_StmtEndIntWHolds
import Theorems.hex_f3.hex_b8.Thm_Formalism_MainNotions_Ext_okpInertG_holds
import Theorems.hex_4d.hex_5b.Thm_Formalism_MainNotions_Ext_inertPrime_holds
import Theorems.hex_3c.hex_e7.Thm_Formalism_MainNotions_Ext_okpInert_of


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
theorem _root_.solution (D : Formalism.BasicNotions.D7) : Formalism.MainNotions.GL3Theta.okpInert D := okpInert_of okpInertG_holds inertPrime_holds D
end Formalism.MainNotions.Ext
