-- Prove2me | solution 1 for Formalism.L2.SG.Pf.StabIntCong.absNorm_mem_ideal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T13:58:30.707229+00:00
-- url     : https://prove2.me/submissions/b87bdbbe-de46-4329-842f-0cd3a77ec4a1

import Mathlib
import Definitions.hex_f6.hex_76.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StabIntPfLat
import Definitions.hex_9d.hex_a8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_AtNormRep
import Definitions.hex_24.hex_2a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StabIntPfCong
import Theorems.hex_7b.hex_72.Thm_Formalism_L2_SG_Pf_StabIntCong_ddS_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.PairVal Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.PtCell Formalism.L2.SG.RealObj
  Formalism.L2.SG.Pf.BlockPermutation Formalism.L2.SG.Pf.StabIntSh Formalism.L2.SG.Pf.StabIntLat
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.StabIntCong
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.L2.SG.Pf.StabIntCong
theorem _root_.solution : ((Ideal.absNorm (ddI D) : ℕ) : D.host.E) ∈ ddS D := by
  rw [ddS_eq, FractionalIdeal.mem_coeIdeal]
  exact ⟨_, Ideal.absNorm_mem (ddI D), map_natCast _ _⟩
end Formalism.L2.SG.Pf.StabIntCong
