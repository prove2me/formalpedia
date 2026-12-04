-- Prove2me | solution 1 for Formalism.L2.SG.PoincareInHH.Cut.gamUnipKu_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T14:19:28.365754+00:00
-- url     : https://prove2.me/submissions/eccf74a3-2bf4-4f62-8be8-ac360fe9748d

import Mathlib
import Definitions.hex_cb.hex_33.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHGamUnipKuProj
import Definitions.hex_ac.hex_17.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHGamUnipKuCore
import Definitions.hex_69.hex_1f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHGamUnipKuGlob
import Definitions.hex_10.hex_11.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHGamUnipKu
import Theorems.hex_3c.hex_5f.Thm_Formalism_L2_SG_PoincareInHH_Cut_GU_coreOfProj
import Theorems.hex_33.hex_48.Thm_Formalism_L2_SG_PoincareInHH_Cut_GU_gamUnipKu_of_projModG
import Theorems.hex_5f.hex_38.Thm_Formalism_L2_SG_PoincareInHH_Cut_GU_globStep_holds
import Theorems.hex_38.hex_d6.Thm_Formalism_L2_SG_PoincareInHH_Cut_GU_projModG_holds
import Theorems.hex_4e.hex_99.Thm_Formalism_L2_SG_PoincareInHH_Cut_latOfLattice_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.PoincareInHH Formalism.L2.SG.PoincareInHH.Cut
open Formalism.L2.SG.Pf.Level
open Formalism.BasicNotions Formalism.L2.SG.HidaSetting
namespace Formalism.L2.SG.PoincareInHH.Cut
theorem _root_.solution {D : D7} (X : HidaSetting D) (u : D.what₂.Word) (hK : X.LevelSubgroupCharacter) : GamUnipKu X u hK :=
  GU.gamUnipKu_of_projModG X u hK (GU.projModG_holds X) (GU.coreOfProj X) (GU.globStep_holds X u hK)
    (latOfLattice_holds X u)
end Formalism.L2.SG.PoincareInHH.Cut
