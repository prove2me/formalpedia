-- Prove2me | Theorems.hex_3a.hex_e3.Thm_ReciprocityTheory_ChartRestriction_G_T0_countable_numberField
-- name    : ReciprocityTheory.ChartRestriction.G.T0.countable_numberField
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T17:03:43.706345+00:00
-- url     : https://prove2.me/theorems/3ae31f4d-9b39-47a0-bde1-c57023453b5e
-- title:
--   T0: countable number Field
-- statement:
--   The T0 construction uses the countable number Field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/HeightTheory/HNormPtsB.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/HeightTheory/HNormPtsB.lean#L9-L10

import Definitions.hex_c6.hex_67.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_HNormDefs
import Definitions.hex_44.hex_f0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_CastAddNeNatAdd
import Definitions.hex_ec.hex_37.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_SacSuccAbove
import Definitions.hex_5c.hex_42.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_HNormPtsB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.T0
open NumberField MvPolynomial MeasureTheory

theorem ReciprocityTheory.ChartRestriction.G.T0.countable_numberField (K : Type) [Field K] [NumberField K] : Countable K := by sorry
