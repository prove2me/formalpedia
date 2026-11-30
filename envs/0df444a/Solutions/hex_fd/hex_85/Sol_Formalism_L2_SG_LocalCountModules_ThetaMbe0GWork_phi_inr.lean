-- Prove2me | solution 1 for Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork.phi_inr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T00:50:47.62977+00:00
-- url     : https://prove2.me/submissions/b63e2e94-4b9c-4e0c-8729-c00ed13d8cdc

import Definitions.hex_e7.hex_0a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_UnitaryGramLifts_ScPhiSymmApply
import Definitions.hex_d7.hex_f4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_UnitaryGramLifts_GamConIff
import Theorems.hex_e5.hex_cb.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_scPhi_coe
import Theorems.hex_cd.hex_9d.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_vecMul_scC_inr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.L2.SG.LocalCountModules.LocCntCommon
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocalCountModules Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork
variable {E : Type} [CommRing E] {O : Subring E} {cj : E →+* E} {qi : E} {r : ℕ} {T T' α : E}
namespace Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork
theorem _root_.solution (h : ScHyp O cj qi T T' α) (Y : Ix r → O) (b : Fin (r + 1)) :
    ((scPhi h Y (Sum.inr b) : O) : E) = (Y (Sum.inr b) : E) * cj (if b = Fin.last r then α else 1) +
      (if b = Fin.last r then (Y (Sum.inl (Fin.last r)) : E) * cj ((α - 1) * qi) else 0) := by
  rw [scPhi_coe, vecMul_scC_inr]
end Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork
