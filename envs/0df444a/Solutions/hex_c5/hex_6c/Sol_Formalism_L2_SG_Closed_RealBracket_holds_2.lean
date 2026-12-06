-- Prove2me | solution 2 for Formalism.L2.SG.Closed.RealBracket_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T04:43:59.266066+00:00
-- url     : https://prove2.me/submissions/b29d946a-baf5-41b9-90d8-22775289c28f

import Definitions.hex_20.hex_05.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_BruhatHaarProved
import Definitions.hex_00.hex_2b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcRealXPS
import Definitions.hex_fb.hex_d8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SGaugeDensPf
import Definitions.hex_a5.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcXSplitPf
import Definitions.hex_1d.hex_0d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcXIntWitt
import Definitions.hex_c5.hex_db.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_AprimeInf
import Definitions.hex_d1.hex_27.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MassDataXLeaves
import Definitions.hex_ce.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstFinal
import Definitions.hex_d8.hex_54.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_RealBracketHolds
import Theorems.hex_55.hex_31.Thm_Formalism_L2_SG_Closed_AprimeInf_holds
import Theorems.hex_67.hex_d7.Thm_Formalism_L2_SG_Closed_JacGauge_holds
import Theorems.hex_4e.hex_63.Thm_Formalism_L2_SG_Pf_NcReal_JX_realBracket_of_jac
import Theorems.hex_5b.hex_80.Thm_Formalism_MainNotions_S_Gauge_gauge_density_exists


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Closed
open Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcReal
variable [Fact PI.AprimeInfW.GaugeVolUD] [Fact Formalism.L2.SG.Pf.WB.RhsWLim]
namespace Formalism.L2.SG.Closed
theorem _root_.solution (hC : Formalism.L2.SG.Pf.NcReal.JX.CovolRef) : Formalism.L2.SG.Pf.NcReal.RealBracket :=
  Formalism.L2.SG.Pf.NcReal.JX.realBracket_of_jac JacGauge_holds hC AprimeInf_holds
    (fun n ε => Formalism.MainNotions.S.Gauge.gauge_density_exists n ε)
end Formalism.L2.SG.Closed
