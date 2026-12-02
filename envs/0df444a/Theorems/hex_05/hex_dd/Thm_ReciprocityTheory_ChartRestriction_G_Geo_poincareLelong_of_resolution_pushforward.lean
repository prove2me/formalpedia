-- Prove2me | Theorems.hex_05.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_Geo_poincareLelong_of_resolution_pushforward
-- name    : ReciprocityTheory.ChartRestriction.G.Geo.poincareLelong_of_resolution_pushforward
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T06:04:19.897338+00:00
-- url     : https://prove2.me/theorems/05ddd54c-9e1e-5293-9e73-517cc8fa5843
-- title:
--   Geo: poincare Lelong of resolution pushforward
-- statement:
--   The Geo construction uses the poincare Lelong of resolution pushforward property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/BirationalGeometry/InterRedZ.lean#L19-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/BirationalGeometry/InterRedZ.lean#L19-L21

import Definitions.hex_82.hex_9c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedE
import Definitions.hex_ad.hex_b1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedG
import Definitions.hex_d3.hex_c6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PotentialContDiffAt
import Definitions.hex_2e.hex_fd.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IntegrableOnTargetOfTsupport
import Definitions.hex_c1.hex_8d.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_SNCAtlas
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
import Definitions.hex_61.hex_6a.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Stokes
import Definitions.hex_f9.hex_78.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PLLocalStatement
import Definitions.hex_e4.hex_82.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedZ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo

theorem ReciprocityTheory.ChartRestriction.G.Geo.poincareLelong_of_resolution_pushforward (hE : ResExistsStatement) (hB : ResBridgeStatement) (hPush : ResDivPushStatement) :
    ArithmeticPoincareLelongFormula := by sorry
