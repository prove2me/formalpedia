-- Prove2me | solution 1 for Formalism.MainNotions.BesselDiscreteSeries.coefWeightedLoc_of_fact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:30:36.007138+00:00
-- url     : https://prove2.me/submissions/03398f2e-845a-4e3d-a7ba-9824792969b6

import Definitions.hex_67.hex_1d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SettingBlocks
import Definitions.hex_3a.hex_ff.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_BesselDiscreteSeries_CoefLocG

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.BesselDiscreteSeries
namespace Formalism.MainNotions.BesselDiscreteSeries
theorem _root_.solution [Fact Formalism.L2.SG.SplitPrimeNormLemmas.CoefWeightedLoc] : Formalism.L2.SG.SplitPrimeNormLemmas.CoefWeightedLoc := Fact.out
end Formalism.MainNotions.BesselDiscreteSeries
