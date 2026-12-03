-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T08:01:02.703225+00:00
-- url     : https://prove2.me/submissions/a38c9ad1-22cd-40f2-90b2-74f4fa66d531

import Definitions.hex_d5.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_SplitSt
import Definitions.hex_37.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_GaussianTailBound
import Definitions.hex_a7.hex_ae.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_SplitG
import Definitions.hex_b9.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ImportsAlt
import Theorems.hex_7f.hex_65.Thm_ReciprocityTheory_ChartRestriction_G_I2_split_bot
import Theorems.hex_50.hex_26.Thm_ReciprocityTheory_ChartRestriction_G_I2_split_pos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open MeasureTheory Complex
namespace ReciprocityTheory.ChartRestriction.G.I2
theorem _root_.solution (hx : Ext.All) : SplitStatement := by
  intro E _ _ _ X DF P
  by_cases h : X.la1 < P.th
  · exact split_pos X P h
  · exact ⟨⊥, split_bot X P h⟩
end ReciprocityTheory.ChartRestriction.G.I2
