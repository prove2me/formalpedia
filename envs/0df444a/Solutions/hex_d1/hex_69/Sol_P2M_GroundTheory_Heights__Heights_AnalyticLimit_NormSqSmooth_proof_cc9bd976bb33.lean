-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_AnalyticLimit_NormSqSmooth_proof_cc9bd976bb33
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:53:14.795362+00:00
-- url     : https://prove2.me/submissions/59ba76a0-f554-485c-868e-b60baab2d8d4

import Mathlib
import Definitions.hex_10.hex_78.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StRegSectionParts
import Definitions.hex_d7.hex_89.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PNormSqSmooth

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open scoped ContDiff
namespace GroundTheory.Heights₂.Heights.AnalyticLimit
namespace NormSqSmooth
theorem _root_.solution : NormSqSmooth.Statement := by
  intro X _ D A U g hg j
  have h1 : ContDiffOn ℝ ∞ (g ∘ (A.chart j).symm)
      ((A.chart j).target ∩ (A.chart j).symm ⁻¹' U) :=
    ((hg j).contDiffOn_of_completeSpace (n := ∞)).restrict_scalars ℝ
  have h2 : ContDiff ℝ ∞ (fun w : ℂ => ‖w‖ ^ 2) := contDiff_norm_sq ℝ
  exact h2.comp_contDiffOn h1
end NormSqSmooth
end GroundTheory.Heights₂.Heights.AnalyticLimit
