-- Prove2me | solution 1 for MainStatements.WeightKernel.identOne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:39:43.707158+00:00
-- url     : https://prove2.me/submissions/820f8ed3-9ac2-4ba9-99eb-98f2fbbb587e

import Definitions.hex_a5.hex_7b.Def_Development_WeilBound_RepresentationTheoryGL_LimitMultiplicityWeights_RegularClassIntegrals_ClosedGraph
import Definitions.hex_27.hex_56.Def_Development_WeilBound_RepresentationTheoryGL_LimitMultiplicityWeights_RegularClassIntegrals_PIdentOne
import Theorems.hex_c3.hex_b4.Thm_MainStatements_WeightKernel_PIdentOne_integral_eq
import Theorems.hex_fd.hex_4c.Thm_MainStatements_WeightKernel_PIdentOne_orig_eq
import Theorems.hex_2d.hex_6f.Thm_MainStatements_WeightKernel_PIdentOne_ne_zero
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set GlobalTheory.AutomorphicL2Unitary GlobalTheory.Orb Matrix
open scoped ContDiff ComplexConjugate
noncomputable section
namespace MainStatements.WeightKernel
theorem _root_.solution : IdentOne := by
  intro H _ _ _ _ _ _ _ _ n ι hι s B hB μ _ dt _ _ φ hφc hφ hφ0 hφs
  exact ⟨_, PIdentOne.ne_zero hι hB μ hφc hφ hφ0 hφs, fun z =>
    (PIdentOne.orig_eq μ z).trans (PIdentOne.integral_eq hι hB μ dt hφc hφ z)⟩
end MainStatements.WeightKernel
