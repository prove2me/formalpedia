-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Cnt.glueProd_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T11:48:14.980465+00:00
-- url     : https://prove2.me/submissions/29e502b3-f516-4bb0-897b-2b1f76538304

import Mathlib
import Definitions.hex_d4.hex_c4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_ExistsPermOfMin
import Definitions.hex_f7.hex_b0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_IsomFixOfExpOf
import Definitions.hex_fe.hex_9f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_GlueProdOfIso
import Theorems.hex_04.hex_dd.Thm_Formalism_L2_SG_Pf_G8_glueProd_of_iso
import Theorems.hex_37.hex_24.Thm_Formalism_L2_SG_Pf_G8_isomFixOfExp_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Cnt
namespace Formalism.L2.SG.Pf.Cnt
theorem _root_.solution (h1 : JordanExists) (h2 : JordanInv) (h3 : JordanIsom) (h6 : GlueLoc) : GlueProd :=
  G8.glueProd_of_iso h1 h2 h6 (G8.isomFixOfExp_of h3)
end Formalism.L2.SG.Pf.Cnt
