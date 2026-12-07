-- Prove2me | solution 2 for ReciprocityTheory.ChartRestriction.DS.HW.MV.inner_def
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:52:55.507886+00:00
-- url     : https://prove2.me/submissions/896c5627-161d-424f-ba3d-4b2083098ad7

import Definitions.hex_7e.hex_bb.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_ModelSpace
import Definitions.hex_52.hex_d2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_ModelInner
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.HW
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}
theorem solution {ε : Fin n → Bool} {m : Fin n → ℤ} (f g : MV ε m) : inner ℂ f g = mvInner f g := by 
  rfl
