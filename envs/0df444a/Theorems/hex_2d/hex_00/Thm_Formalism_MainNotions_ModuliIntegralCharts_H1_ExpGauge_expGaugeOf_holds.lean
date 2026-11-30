-- Prove2me | Theorems.hex_2d.hex_00.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_ExpGauge_expGaugeOf_holds
-- name    : Formalism.MainNotions.ModuliIntegralCharts.H1.ExpGauge.expGaugeOf_holds
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T07:04:29.994138+00:00
-- url     : https://prove2.me/theorems/2d008898-02cf-5db8-a403-561cb15d4b74
-- title:
--   Exp Gauge: exp Gauge Of holds
-- statement:
--   The Exp Gauge construction uses the exp Gauge Of holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/GeneratorPowers/ExpGauge.lean#L33-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/GeneratorPowers/ExpGauge.lean#L33-L33

import Definitions.hex_8d.hex_86.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ExpTie
import Definitions.hex_77.hex_20.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CocChart
import Definitions.hex_7f.hex_bd.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_SubstCoeRename
import Definitions.hex_9d.hex_a4.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_PhTwoValHolds
import Definitions.hex_3f.hex_e0.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ExpGJAd
import Definitions.hex_6b.hex_13.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ExpGUPf
import Definitions.hex_f6.hex_31.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ExpGOPf
import Definitions.hex_c8.hex_ee.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ExpActOf
import Definitions.hex_98.hex_ed.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ExpGauge
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.ExpGauge
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj

theorem Formalism.MainNotions.ModuliIntegralCharts.H1.ExpGauge.expGaugeOf_holds (hE : LinEigSt) : ExpGaugeOfSt := by sorry
