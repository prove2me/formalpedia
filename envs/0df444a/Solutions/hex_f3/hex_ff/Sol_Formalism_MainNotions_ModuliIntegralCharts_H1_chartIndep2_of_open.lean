-- Prove2me | solution 1 for Formalism.MainNotions.ModuliIntegralCharts.H1.chartIndep2_of_open
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T23:10:11.626967+00:00
-- url     : https://prove2.me/submissions/766caf2e-e763-4ccf-a457-0d4ad00e0c5d

import Definitions.hex_30.hex_4d.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndVerbB
import Definitions.hex_5c.hex_5d.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ExpChartOf
import Definitions.hex_c8.hex_ee.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ExpActOf
import Definitions.hex_8c.hex_94.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ExpTiePf
import Definitions.hex_e5.hex_c9.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ExpUniqChart
import Definitions.hex_5f.hex_04.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GaugeUniqPf
import Definitions.hex_a5.hex_3a.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_EvalSinglePointId
import Definitions.hex_29.hex_02.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_KillAddVal
import Definitions.hex_67.hex_84.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_PsiCover
import Definitions.hex_b1.hex_52.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_HarmInvPf
import Definitions.hex_ed.hex_7c.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndAll
import Theorems.hex_22.hex_6b.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_ExpUniqChart_expUniqTan
import Theorems.hex_a1.hex_48.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_chartIndep2_of_fix
import Theorems.hex_9e.hex_67.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_chartIndepTrunc_of
import Theorems.hex_8f.hex_56.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_expActOf_of
import Theorems.hex_d8.hex_28.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_expChartOf_of
import Theorems.hex_1c.hex_75.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_gaugeUniq_of_global
import Theorems.hex_96.hex_75.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_germFix_holds
import Theorems.hex_0f.hex_01.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_linEigSt_holds
import Theorems.hex_85.hex_d6.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_tie_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Out NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor
namespace Formalism.MainNotions.ModuliIntegralCharts.H1
theorem _root_.solution (hGauge : ExpGaugeOfSt) (hKill : KillAddValSt) (hGlob : GlobalFnsSt)
    (hFix : FrTruncFixSt) (hInv : HarmInvSt) : ChartIndepSt2 :=
  chartIndep2_of_fix
    (chartIndepTrunc_of (expChartOf_of (expActOf_of linEigSt_holds)) hGauge tie_holds ExpUniqChart.expUniqTan
      (gaugeUniq_of_global hGlob) hKill)
    hFix germFix_holds hInv
end Formalism.MainNotions.ModuliIntegralCharts.H1
