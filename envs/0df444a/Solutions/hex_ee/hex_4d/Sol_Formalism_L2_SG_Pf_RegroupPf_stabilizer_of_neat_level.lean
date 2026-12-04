-- Prove2me | solution 1 for Formalism.L2.SG.Pf.RegroupPf.stabilizer_of_neat_level
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T16:12:38.88726+00:00
-- url     : https://prove2.me/submissions/d9b464e1-1a00-4d6f-974c-893c1d98fc6e

import Definitions.hex_6d.hex_11.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RegroupPfStabFlag
import Definitions.hex_0f.hex_43.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RegroupPfStabNFinal
import Theorems.hex_10.hex_9e.Thm_Formalism_L2_SG_Pf_RegroupPf_flag_stabilizer_holds
import Theorems.hex_6a.hex_09.Thm_Formalism_L2_SG_Pf_RegroupPf_lattice_stabilizer_holds
import Theorems.hex_75.hex_9e.Thm_Formalism_L2_SG_Pf_RegroupPf_orthogonal_stabilizer_of_neat
import Theorems.hex_2b.hex_00.Thm_Formalism_L2_SG_Pf_RegroupPf_stabNC_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.RegroupPf
open Formalism.BasicNotions Formalism.L2.SG.Full
namespace Formalism.L2.SG.Pf.RegroupPf
theorem _root_.solution
    (hN : ∀ (D : D7) (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (Y : Full X) (u : D.what₂.Word), X.LevelSubgroupNormalized →
      Formalism.L2.SG.PoincareInHH.Cut.NeatKu X u Y.hK) : StabNC :=
  stabNC_of lattice_stabilizer_holds flag_stabilizer_holds (orthogonal_stabilizer_of_neat hN)
end Formalism.L2.SG.Pf.RegroupPf
