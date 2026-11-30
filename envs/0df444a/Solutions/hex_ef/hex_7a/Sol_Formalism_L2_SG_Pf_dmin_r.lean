-- Prove2me | solution 1 for Formalism.L2.SG.Pf.dmin_r
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T12:30:00.786049+00:00
-- url     : https://prove2.me/submissions/15903708-a5e9-49e8-9143-8270da8a6c66

import Definitions.hex_e2.hex_94.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_SupportG
import Definitions.hex_17.hex_af.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SupportLoc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open Matrix NumberField IsDedekindDomain Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups ValuativeRel
open scoped BigOperators
variable {D : Formalism.BasicNotions.D7}
namespace Formalism.L2.SG.Pf
theorem _root_.solution (w : Point D.host.E (D.R.rS + 1)) :
    Dmin w D.R.rS = ((ptMat w).submatrix Fin.castSucc Fin.castSucc).det := by
  unfold Dmin
  rw [dif_pos (Nat.le_succ _)]
  rfl
end Formalism.L2.SG.Pf
