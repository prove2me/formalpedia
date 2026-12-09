-- Prove2me | solution 1 for CompanionTheory.HU.siegel_mass_rank_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-09T20:37:58.585991+00:00
-- url     : https://prove2.me/submissions/ffa984a9-05e8-454b-aa7a-ce1268e5511a

import Mathlib
import Definitions.hex_ff.hex_c9.Def_CompanionTheory_AutomorphicTheory_SiegelUnitTheory_UnitsAinf
import Definitions.hex_f6.hex_4c.Def_CompanionTheory_AutomorphicTheory_SiegelUnitTheory_ClassNumberMass
import Definitions.hex_7a.hex_ce.Def_CompanionTheory_AutomorphicTheory_SiegelUnitTheory_VolumeSignatureIndependent
import Theorems.hex_81.hex_b6.Thm_CompanionTheory_HU_sw1b2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory CompanionTheory.HU
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.StandardLattice Formalism.L2.GlobalTheoryTheory.GenusMassVolumes
namespace CompanionTheory.HU
theorem _root_.solution : SiegelOneAll := fun F E _ _ _ _ _ σ h M J hJ => sw1b2 F E σ h M J hJ
end CompanionTheory.HU
