-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.numerical_closed_of_threshold
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:20:04.642265+00:00
-- url     : https://prove2.me/submissions/e6b67009-61c7-45e5-bf65-2bc9f4e56c31

import Definitions.hex_4e.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_NcSize
import Definitions.hex_14.hex_5b.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_NumericalFamilyOfThreshold
import Theorems.hex_4e.hex_39.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_nc_de
import Theorems.hex_b1.hex_da.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_numerical_closed_of_need


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.BasicNotions Finset
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution (C₀ : ℝ) (h9 : 9 ≤ C₀) (h : nc_Need3 C₀) : Formalism.MainNotions.FormalGroupSystem.NumericalComparisonUniform :=
  numerical_closed_of_need C₀ fun D L X Y K h1 h2 h3 hr hs hT hL u w hg hlog t0 ht0 j hj =>
    have H := h D L X Y K h1 h2 h3 hr hs hT hL u w hg hlog t0 ht0 j hj
    ⟨nc_de X Y K hT hL u w hg t0 ht0 j hj (h9.trans h1) (h9.trans h2) hlog H.1, H.2⟩
end Formalism.MainNotions.FormalGroupSystem.Pf
