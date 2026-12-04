-- Prove2me | Theorems.hex_03.hex_ef.Thm_ReciprocityTheory_ChartRestriction_G_H1_cmLiftCondition_of_dimSplit
-- name    : ReciprocityTheory.ChartRestriction.G.H1.cmLiftCondition_of_dimSplit
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T07:58:54.768435+00:00
-- url     : https://prove2.me/theorems/03ef542e-2aca-4505-8e10-0e4228bebe4d
-- title:
--   H1: cm Lift Condition of dim Split
-- statement:
--   The H1 construction uses the cm Lift Condition of dim Split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/FirstCohomology/OneCFinal.lean#L19-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/FirstCohomology/OneCFinal.lean#L19-L24

import Definitions.hex_d1.hex_2d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_OneCPf
import Definitions.hex_bd.hex_cc.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_AlphaBarEnum
import Definitions.hex_9b.hex_e6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_AlphaPair
import Definitions.hex_d6.hex_32.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_PhiPow
import Definitions.hex_46.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_QuadraticAlgebraValuation
import Definitions.hex_d9.hex_85.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullGenPf
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_a8.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_LevelFrameOfLaws
import Definitions.hex_5e.hex_7e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PeriodicValuation
import Definitions.hex_c9.hex_da.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_OneCFinal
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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.H1
open ReciprocityTheory.ChartRestriction.G.DVR

theorem ReciprocityTheory.ChartRestriction.G.H1.cmLiftCondition_of_dimSplit (hL : ReciprocityTheory.ChartRestriction.G.Out.Laws) (h1c : PositiveValuationMaximalIdeal) (h2f : DvrLevelFrame)
    (h3 : FiniteOrderValuationInvariance) (hU : UUStatement) (hC : CanonLiftFixStatement) (hdim : DimSplitStatement) :
    OneCStatement := by sorry
