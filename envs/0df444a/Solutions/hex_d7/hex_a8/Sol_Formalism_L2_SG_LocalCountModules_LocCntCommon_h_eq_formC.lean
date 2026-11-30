-- Prove2me | solution 1 for Formalism.L2.SG.LocalCountModules.LocCntCommon.h_eq_formC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:46:49.638113+00:00
-- url     : https://prove2.me/submissions/e7fffec6-ce04-4dcb-9240-ca61776def63

import Definitions.hex_9c.hex_b4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_SharpSpanCounting_ThetaC
import Definitions.hex_a8.hex_45.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_SharpSpanCounting_HSumRight
import Theorems.hex_ec.hex_58.Thm_Formalism_L2_SG_LocalCountModules_LocCntCommon_h_eq_form
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel Formalism.MainNotions.S.Loc Formalism.L2.SG.LsDatumA
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocalCountModules Formalism.L2.SG.LocalCountModules.LocCntCommon
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] (H : HermSp M V)
namespace Formalism.L2.SG.LocalCountModules.LocCntCommon
theorem _root_.solution {r : ℕ} {t : Term V M r} (hg : GoodL H t) (u w : ↥(MMsharp H t)) :
    H.h u w = formC M.L.O (M.L.cj : E →+* E) (H.Zhat t.f t.f') (algebraMap F E t.T)
      (algebraMap F E t.T') (sharpEquiv H t (unit_gramH H hg) u)
      (sharpEquiv H t (unit_gramH H hg) w) := by
  rw [h_eq_form H (H.MMfam t) (unit_gramH H hg) u w ((mem_MMsharp_iff H t u).1 u.2).1, formC,
    ← gramH_eq H hg]
  rfl
end Formalism.L2.SG.LocalCountModules.LocCntCommon
