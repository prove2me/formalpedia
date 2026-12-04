-- Prove2me | solution 1 for Formalism.L2.SG.Pf.StabIntCong.mem_qd_of_qq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T15:03:26.641487+00:00
-- url     : https://prove2.me/submissions/bed8a619-c358-4269-be38-a1f9b7d76085

import Mathlib
import Definitions.hex_f6.hex_76.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StabIntPfLat
import Definitions.hex_9d.hex_a8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_AtNormRep
import Definitions.hex_24.hex_2a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StabIntPfCong
import Theorems.hex_b9.hex_39.Thm_Formalism_L2_SG_Pf_StabIntCong_one_mem_one_FI
import Theorems.hex_5a.hex_41.Thm_Formalism_L2_SG_Pf_StabIntCong_mem_dd_of_int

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
theorem _root_.solution {h : ℕ} {x : D.host.E} (hx : x ∈ (qq D : FI D)) : x ∈ qdPow D h := by
  unfold qdPow
  have := FractionalIdeal.mul_mem_mul hx (mem_dd_of_int (h := h) one_mem_one_FI)
  rwa [mul_one] at this
end Formalism.L2.SG.Pf.StabIntCong
