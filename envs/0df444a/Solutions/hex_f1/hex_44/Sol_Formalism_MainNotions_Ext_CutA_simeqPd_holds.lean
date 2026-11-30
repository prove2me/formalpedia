-- Prove2me | solution 1 for Formalism.MainNotions.Ext.CutA.simeqPd_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:22:35.165222+00:00
-- url     : https://prove2.me/submissions/dddd8a66-f632-4ce0-bcd8-9b4dde30ea89

import Definitions.hex_62.hex_4b.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_SimeqLimit
import Definitions.hex_2b.hex_68.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_PhNormOfUnits
import Definitions.hex_c9.hex_75.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_CubeOfTwoIdentities
import Definitions.hex_b7.hex_fb.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SimeqPdInt
import Definitions.hex_8b.hex_5f.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_BiaddZpLin
import Definitions.hex_27.hex_d2.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_PhNormUnits
import Definitions.hex_87.hex_5c.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_PhNormLimit
import Definitions.hex_32.hex_61.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_BeDiagZp
import Definitions.hex_49.hex_f3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_RetcutA
import Theorems.hex_8c.hex_70.Thm_simeq_pd_integral


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.Ext Formalism.MainNotions.Ext.CutA
namespace Formalism.MainNotions.Ext.CutA
theorem _root_.solution : SimeqPd := simeq_pd_integral
end Formalism.MainNotions.Ext.CutA
