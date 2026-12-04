-- Prove2me | solution 1 for Formalism.L2.SG.Pf.FibQ.cq_map_cj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T13:39:24.266863+00:00
-- url     : https://prove2.me/submissions/9b6e6951-a3e4-4b5b-9385-339166b0821f

import Mathlib
import Definitions.hex_63.hex_04.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MemROf
import Definitions.hex_2f.hex_45.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_IntMTranspose
import Theorems.hex_74.hex_14.Thm_Formalism_L2_SG_Pf_Cnt_DualityBasisChange_cj_mem_O
import Theorems.hex_03.hex_4f.Thm_Formalism_MainNotions_LocalModelPeriodLattices_cj_mem_O
import Theorems.hex_f4.hex_3d.Thm_PI_LocCntLat_GC_cj_mem_O
import Theorems.hex_7c.hex_61.Thm_PI_LocHerm_SlopeTestRemainingChoices_cj_mem_O


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical Matrix
open ValuativeRel
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FibQ
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups PI.PairValDefs PI.NRCW IsDedekindDomain
  Formalism.L2.SG.TermLoc
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (Z : LocDat D) (p : PlF D) (g : Formalism.MainNotions.S.Loc.SplitG (Z.M p).L)
namespace Formalism.L2.SG.Pf.FibQ
theorem _root_.solution {X : Formalism.L2.SG.LsDatumB.MatP D p} (hX : Cq Z p g X) : Cq Z p g (X.map (Z.M p).L.cj) := fun i j => by
  obtain ⟨o, ho, he⟩ := hX i j
  refine ⟨(Z.M p).L.cj o, PI.LocCntLat.GC.cj_mem_O _ ho, ?_⟩
  rw [Matrix.map_apply, he, map_mul, AlgEquiv.commutes]
end Formalism.L2.SG.Pf.FibQ
