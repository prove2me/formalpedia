-- Prove2me | Theorems.hex_16.hex_e5.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_ExpUniqChart_epsMul_one
-- name    : Formalism.MainNotions.ModuliIntegralCharts.H1.ExpUniqChart.epsMul_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:29:55.537989+00:00
-- url     : https://prove2.me/theorems/16e5dc88-22cb-56fd-9052-945a7fc88f07
-- title:
--   Exp Uniq Chart: eps Mul one
-- statement:
--   The Exp Uniq Chart construction uses the eps Mul one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/GeneratorPowers/ExpUniqChart.lean#L25-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/GeneratorPowers/ExpUniqChart.lean#L25-L26

import Definitions.hex_ea.hex_39.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ExpUniqGlue
import Definitions.hex_e2.hex_ee.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndExp
import Definitions.hex_e5.hex_c9.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ExpUniqChart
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
open Formalism Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.ExpUniqChart
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor NumberField Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory

theorem Formalism.MainNotions.ModuliIntegralCharts.H1.ExpUniqChart.epsMul_one {S : Type} [CommRing S] : epsMul (1 : S) = RingHom.id (DualNumber S) := by sorry
