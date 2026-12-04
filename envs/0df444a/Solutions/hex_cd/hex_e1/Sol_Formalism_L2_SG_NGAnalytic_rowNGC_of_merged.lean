-- Prove2me | solution 1 for Formalism.L2.SG.NGAnalytic.rowNGC_of_merged
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T16:03:07.097394+00:00
-- url     : https://prove2.me/submissions/418c0775-8214-4bea-8404-ecc1775287a3

import Mathlib
import Definitions.hex_e1.hex_93.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StepHeightOfNormOne
import Definitions.hex_4b.hex_d0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_MassDataConc
import Definitions.hex_b6.hex_ad.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGAnalytic
import Theorems.hex_77.hex_42.Thm_Formalism_L2_SG_NGAnalytic_ngCut2C_of_merged
import Theorems.hex_e0.hex_f8.Thm_Formalism_L2_SG_NGCut_sizes_of_hypotheses
import Theorems.hex_4a.hex_c8.Thm_Formalism_L2_SG_NGCut_stepClass_of_equiv
import Theorems.hex_f4.hex_8b.Thm_Formalism_L2_SG_NGCut_stepHeight_of_normOne
import Theorems.hex_4b.hex_6a.Thm_Formalism_L2_SG_NGData_counting_bound_of_joint_chain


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
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.FourierDecayAlt Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.NGCut
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.NGAnalytic
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.SG.NGAnalytic
theorem _root_.solution (hR : PN.RowNGJoint) (hCh : PN.NGChain) (hM : StepAnalyticConstants) (hE : CorankOneEquivalence)
    (hN : StepNormals) (hP : StepPoints) (hO : StepNormOne) : RowNGC :=
  counting_bound_of_joint_chain hR hCh
    (ngCut2C_of_merged hM sizes_of_hypotheses (stepClass_of_equiv hE) hN hP (stepHeight_of_normOne hO))
end Formalism.L2.SG.NGAnalytic
