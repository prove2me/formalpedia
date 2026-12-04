-- Prove2me | solution 1 for Formalism.L2.SG.Pf.fullExists_of_TR_Loc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T15:31:38.926486+00:00
-- url     : https://prove2.me/submissions/7cba0e9d-43b4-430f-8c61-72954c28190f

import Mathlib
import Definitions.hex_85.hex_cf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LatDict
import Definitions.hex_48.hex_08.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LatDictZPfG
import Definitions.hex_8c.hex_bc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LatDictZPfZ
import Definitions.hex_fd.hex_27.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_WuDefiniteHolds
import Definitions.hex_27.hex_23.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LatDictFinal
import Theorems.hex_00.hex_ea.Thm_Formalism_L2_SG_Pf_lattice_steps_hold
import Theorems.hex_36.hex_9c.Thm_Formalism_L2_SG_Pf_full_exists_of_lattice_steps
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open Formalism.BasicNotions
namespace Formalism.L2.SG.Pf
theorem _root_.solution (h1 : TRExistsC) (h4 : LocC) : Formalism.L2.SG.Full.FullExists :=
  full_exists_of_lattice_steps h1 lattice_steps_hold h4
end Formalism.L2.SG.Pf
