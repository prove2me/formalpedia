-- Prove2me | solution 1 for Formalism.MainNotions.Ext.sigmaStarEx_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:14:40.648548+00:00
-- url     : https://prove2.me/submissions/480d21c1-189b-455f-ac75-66ba358be741

import Definitions.hex_a9.hex_cf.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_SigmaStarUniq
import Definitions.hex_3f.hex_4b.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_AreaLat
import Definitions.hex_6f.hex_18.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_TransInvLat
import Definitions.hex_4a.hex_4f.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SigmaStarUniq
import Definitions.hex_11.hex_d5.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_DiscrNe
import Definitions.hex_06.hex_28.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SigmaStarEx
import Definitions.hex_b7.hex_b0.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_RetLat
import Theorems.hex_a8.hex_9d.Thm_sigma_star_exists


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
theorem _root_.solution : SigmaStarEx := sigma_star_exists
end Formalism.MainNotions.Ext
