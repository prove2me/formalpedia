-- Prove2me | solution 1 for PositivityTheory.RgHe3.trialData.norm_sub_sq_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T22:22:49.960746+00:00
-- url     : https://prove2.me/submissions/ff6d4d56-a16b-4e42-a2f1-cb8d02b7ea93

import Definitions.hex_fb.hex_f6.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_Restrict
import Definitions.hex_a6.hex_81.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_Unitary
import Definitions.hex_c5.hex_17.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_NormDifferenceBounds_TrialOfInputs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.RgHe3
open ReciprocityTheory.ChartRestriction.DS PositivityTheory.UnitaryDecomposition PositivityTheory.RgHe
open PositivityTheory.RgHe3.trialData
namespace PositivityTheory.RgHe3.trialData
theorem _root_.solution {V : Type} [SeminormedAddCommGroup V] (p q : V) :
    ‖p - q‖ ^ 2 ≤ 2 * ‖p‖ ^ 2 + 2 * ‖q‖ ^ 2 := by
  have h := norm_sub_le p q
  have h0 := norm_nonneg (p - q)
  nlinarith [norm_nonneg p, norm_nonneg q, sq_nonneg (‖p‖ - ‖q‖)]
end PositivityTheory.RgHe3.trialData
