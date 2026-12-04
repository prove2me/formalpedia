-- Prove2me | solution 1 for Formalism.L2.S.S7.UnfoldingBorel.UnfoldVol_of_borel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:32:19.976785+00:00
-- url     : https://prove2.me/submissions/d99e7056-1aab-41ad-b151-93bbf44065db

import Mathlib
import Definitions.hex_c7.hex_f5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirVolumeRatios_VolumeClassRepresentatives_UnfoldingVolume
import Definitions.hex_66.hex_b8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirVolumeRatios_VolumeClassRepresentatives_FundamentalDomainSubgroups
import Definitions.hex_77.hex_04.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirVolumeRatios_VolumeClassRepresentatives_UnfoldingBorel
import Theorems.hex_b0.hex_6f.Thm_Formalism_L2_S_S7_FundamentalDomainSubgroups_FundInfExists_holds
import Theorems.hex_d1.hex_35.Thm_Formalism_L2_S_S7_UnfoldingVolume_UnfoldVol_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.S Formalism.L2.S.S7 Formalism.L2.S.S7.UnfoldingBorel
namespace Formalism.L2.S.S7.UnfoldingBorel
theorem _root_.solution (hB : Formalism.L2.SG.LitS.BorelClassFinite) : Formalism.MainNotions.FundamentalDomainUnfolding.UnfoldVol :=
  Formalism.L2.S.S7.UnfoldingVolume.UnfoldVol_holds hB Formalism.L2.S.S7.FundamentalDomainSubgroups.FundInfExists_holds
end Formalism.L2.S.S7.UnfoldingBorel
