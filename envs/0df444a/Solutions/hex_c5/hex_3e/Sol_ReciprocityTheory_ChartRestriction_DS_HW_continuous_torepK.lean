-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.HW.continuous_torepK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T07:18:24.062548+00:00
-- url     : https://prove2.me/submissions/681e6245-8400-461e-9c9a-2bc71577917c

import Definitions.hex_df.hex_52.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_Weight
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_d0.hex_44.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_ContinuousTorepK

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.HW
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.HW
theorem _root_.solution (ε : Fin n → Bool) :
    Continuous (fun x : Kset ε => torepK ε x.2) := by
  unfold torepK
  refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
  refine Units.continuous_iff.2 ⟨continuous_subtype_val, ?_⟩
  exact continuous_star.comp continuous_subtype_val
end ReciprocityTheory.ChartRestriction.DS.HW
