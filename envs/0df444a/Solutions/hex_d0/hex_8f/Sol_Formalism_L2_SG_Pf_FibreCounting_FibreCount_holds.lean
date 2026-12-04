-- Prove2me | solution 1 for Formalism.L2.SG.Pf.FibreCounting.FibreCount_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T06:13:03.856338+00:00
-- url     : https://prove2.me/submissions/3dba2688-92a9-4672-8bf5-8179e43aa220

import Mathlib
import Definitions.hex_3c.hex_eb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_SubMemOfIndQ
import Definitions.hex_e5.hex_d8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ActRow
import Definitions.hex_e2.hex_21.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_AmpIota
import Definitions.hex_a3.hex_ab.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_UnipotentInLevelSubgroup
import Definitions.hex_ff.hex_d9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_FibreCountHolds
import Theorems.hex_42.hex_b3.Thm_Formalism_L2_SG_Closed_NeatKu_holds
import Theorems.hex_6a.hex_9e.Thm_Formalism_L2_SG_Pf_Act_rowFree_of
import Theorems.hex_5d.hex_aa.Thm_Formalism_L2_SG_Pf_FibreCounting_fibreCount_of
import Theorems.hex_75.hex_2b.Thm_Formalism_L2_SG_Pf_iotaRepC_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FibreCounting
namespace Formalism.L2.SG.Pf.FibreCounting
theorem _root_.solution {D : D7} {X : HidaSetting D} (Y : Full X) : Formalism.L2.SG.LoopTieOf.FibreCount Y :=
  fibreCount_of (Formalism.L2.SG.Pf.Act.rowFree_of (fun u' => Formalism.L2.SG.Closed.NeatKu_holds X u' Y.hK)
    Formalism.L2.SG.Pf.iotaRepC_holds)
end Formalism.L2.SG.Pf.FibreCounting
