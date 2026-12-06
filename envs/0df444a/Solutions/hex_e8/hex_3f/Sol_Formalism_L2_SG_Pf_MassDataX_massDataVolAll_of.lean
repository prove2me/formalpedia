-- Prove2me | solution 1 for Formalism.L2.SG.Pf.MassDataX.massDataVolAll_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T19:43:43.644198+00:00
-- url     : https://prove2.me/submissions/868f045c-7b04-4cc1-8eeb-f64e9b3ab1eb

import Definitions.hex_96.hex_3b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_TheoremSRecursion
import Definitions.hex_c0.hex_82.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_MassDataVolumesS
import Definitions.hex_53.hex_e3.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_MassDataLevelS
import Definitions.hex_d0.hex_cf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MassDataXMasses
import Definitions.hex_95.hex_31.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MassDataXColumns
import Definitions.hex_c8.hex_db.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MassDataXRed
import Definitions.hex_6a.hex_a0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MassDataXVolAll
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_c6.hex_13.Thm_Formalism_FourierDecayAlt_P_OneLevelCoefficients_X0
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_4c.hex_0e.Thm_Formalism_L2_SG_Pf_MassDataX_inColumnsAt_holds
import Theorems.hex_95.hex_6d.Thm_Formalism_L2_SG_Pf_MassDataX_inIndicesAt_holds
import Theorems.hex_e6.hex_12.Thm_Formalism_L2_SG_Pf_MassDataX_inMassesAt_holds
import Theorems.hex_a2.hex_1e.Thm_MassDataLevelSSteps_inLevelSAt_holds
import Theorems.hex_18.hex_bd.Thm_PI_VolStabS_MassDataS_inVolumesAt_of_SWS
import Theorems.hex_0e.hex_8a.Thm_level_s_at_instance


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.MassDataX
namespace Formalism.L2.SG.Pf.MassDataX
theorem _root_.solution (hSW : PI.VolStabS.MassDataS.SWXS) :
    Formalism.L2.SG.PoincareAmplitudeLowerBounds.MassDataVolAll := by
  intro D T u u' X0 sd C Th Q i0 i0' νq
  refine ⟨PI.VolStabS.MassDataS.inVolumesAt_of_SWS hSW _ _ _ _ _ _ _ _ _ _, ?_, ?_, ?_, ?_⟩
  · first
      | apply level_s_at_instance
      | apply PI.Final.level_s_at_instance
      | apply PI.level_s_at_instance
      | apply MassDataLevelSSteps.inLevelSAt_holds
      | apply PI.MassDataLevelSSteps.inLevelSAt_holds
      | apply PI.UnitaryGroupMassFormula.MassDataLevelSSteps.inLevelSAt_holds
  · apply inMassesAt_holds
  · apply inColumnsAt_holds
  · apply inIndicesAt_holds
end Formalism.L2.SG.Pf.MassDataX
