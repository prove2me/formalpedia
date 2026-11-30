-- Prove2me | Theorems.hex_31.hex_de.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_chartIndep2_of_gauge_glob
-- name    : Formalism.MainNotions.ModuliIntegralCharts.H1.chartIndep2_of_gauge_glob
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:27:10.009957+00:00
-- url     : https://prove2.me/theorems/31de1259-fb3f-5717-80c0-c48582e2a8db
-- title:
--   H1: chart Indep2 of gauge glob
-- statement:
--   The H1 construction uses the chart Indep2 of gauge glob property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/GeneratorPowers/CIndTop.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/GeneratorPowers/CIndTop.lean#L12-L13

import Definitions.hex_ed.hex_7c.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndAll
import Definitions.hex_8a.hex_1e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndFrFixAsm
import Definitions.hex_b7.hex_8c.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FrRatio
import Definitions.hex_98.hex_ed.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ExpGauge
import Definitions.hex_cf.hex_65.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndTop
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
open NumberField

theorem Formalism.MainNotions.ModuliIntegralCharts.H1.chartIndep2_of_gauge_glob (hGauge : ExpGaugeOfSt) (hGlob : ReciprocityTheory.ChartRestriction.G.Out.GlobalFnsSt) : ChartIndepSt2 := by sorry
