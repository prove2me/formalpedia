-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NcReal.JX.EC.continuous_sJ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-30T14:24:32.823152+00:00
-- url     : https://prove2.me/submissions/ab3d75be-6cd5-4e08-9a6e-dfd260da5688

import Definitions.hex_c5.hex_05.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcRealXECPfA
import Definitions.hex_54.hex_12.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcRealXECPfB
import Theorems.hex_d6.hex_4c.Thm_Formalism_L2_SG_Pf_NcReal_JX_EC_continuous_fromC
import Theorems.hex_fb.hex_28.Thm_Formalism_L2_SG_Pf_NcReal_JX_EC_continuous_expLJ
import Theorems.hex_18.hex_8f.Thm_WlocSk_NB_continuous_psiC
import Theorems.hex_d2.hex_b2.Thm_WlocSk_NB_continuous_psiR


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcReal Formalism.L2.SG.Pf.NcReal.JX Formalism.L2.SG.Pf.NcReal.JX.EC
open Formalism.QuantumDeterminants WlocSk.NB
open Formalism.MainNotions.BridgeCSB (Fil lieN dg)
variable {k r : ℕ}
namespace Formalism.L2.SG.Pf.NcReal.JX.EC
theorem _root_.solution : Continuous (sJ (k := k) (r := r)) :=
  continuous_fromC.comp ((continuous_psiC.comp continuous_expLJ).prodMk (continuous_psiR.comp continuous_expLJ))
end Formalism.L2.SG.Pf.NcReal.JX.EC
