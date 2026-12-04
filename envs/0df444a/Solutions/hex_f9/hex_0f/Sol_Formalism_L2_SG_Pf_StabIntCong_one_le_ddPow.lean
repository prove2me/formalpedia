-- Prove2me | solution 1 for Formalism.L2.SG.Pf.StabIntCong.one_le_ddPow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T14:23:19.201397+00:00
-- url     : https://prove2.me/submissions/e0829d37-dc21-4405-a32c-8da0fba7bc9e

import Mathlib
import Definitions.hex_f6.hex_76.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StabIntPfLat
import Definitions.hex_9d.hex_a8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_AtNormRep
import Definitions.hex_24.hex_2a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StabIntPfCong
import Theorems.hex_ec.hex_95.Thm_Formalism_L2_SG_Pf_StabIntCong_ddS_pow_le_one
import Theorems.hex_6b.hex_c3.Thm_Formalism_L2_SG_Pf_StabIntLat_ddS_ne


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
theorem _root_.solution (h : ℕ) : (1 : FI D) ≤ ddPow D h := by
  unfold ddPow
  rw [zpow_neg, zpow_natCast]
  have := FractionalIdeal.inv_anti_mono (pow_ne_zero h (ddS_ne (D := D))) one_ne_zero (ddS_pow_le_one (D := D) h)
  rwa [inv_one] at this
end Formalism.L2.SG.Pf.StabIntCong
