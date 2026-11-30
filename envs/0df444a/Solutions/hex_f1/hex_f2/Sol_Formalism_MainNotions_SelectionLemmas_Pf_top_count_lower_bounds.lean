-- Prove2me | solution 1 for Formalism.MainNotions.SelectionLemmas.Pf.top_count_lower_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:57:46.391081+00:00
-- url     : https://prove2.me/submissions/a1c469d6-691d-424b-98fb-9b337f47abd6

import Definitions.hex_c6.hex_1d.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_FrobeniusReductionProduct
import Definitions.hex_ff.hex_68.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_WordOrderBoundOfNumericBound
import Definitions.hex_5e.hex_37.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_LateVectorsDistinctTops
import Definitions.hex_24.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_DiscriminantNonzeroModUniformiser
import Theorems.hex_51.hex_60.Thm_Formalism_MainNotions_SelectionLemmas_Pf_top_count_lower_bounds_of_occurrence
import Theorems.hex_98.hex_30.Thm_Formalism_MainNotions_SelectionLemmas_Pf_top_occurs_in_at_most_two_segments


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas
namespace Formalism.MainNotions.SelectionLemmas.Pf
theorem _root_.solution (C₀ : ℝ) (hC : 32 ≤ C₀) : TopCountLowerBounds C₀ := top_count_lower_bounds_of_occurrence C₀ hC top_occurs_in_at_most_two_segments
end Formalism.MainNotions.SelectionLemmas.Pf
