-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.jOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T10:09:06.037783+00:00
-- url     : https://prove2.me/submissions/77675d5c-2b87-47ef-9db6-92a750ee61f3

import Definitions.hex_d5.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_SplitSt
import Definitions.hex_37.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_GaussianTailBound
import Definitions.hex_94.hex_e0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_CardChoiceLe
import Definitions.hex_13.hex_11.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_HfNormLeTwo
import Theorems.hex_a7.hex_f3.Thm_ReciprocityTheory_ChartRestriction_G_I2_jof_core

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open MeasureTheory Complex NumberField
namespace ReciprocityTheory.ChartRestriction.G.I2
theorem _root_.solution (hx : Ext.All) (hs : SplitStatement) (hc : CharStatement) (ht : ColTorusStatement)
    (ha : ColAbelStatement) (he : ColEmptyStatement) : JStatement := by
  intro E _ _ _ X n nb bs hD P
  exact jof_core hx hs hc ht ha he X bs hD P
end ReciprocityTheory.ChartRestriction.G.I2
