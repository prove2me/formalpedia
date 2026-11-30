-- Prove2me | solution 1 for GroundTheory.Automorphic.Sobolev.memSobolev_zero_distribution
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T09:05:07.214961+00:00
-- url     : https://prove2.me/submissions/e592a65f-50b4-4cef-ad16-3cbbd7dfced8

import Mathlib
import Definitions.hex_32.hex_b8.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticSolutions
import Definitions.hex_df.hex_1b.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticParametrix
import Theorems.hex_b4.hex_c7.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_memSobolev_toDistribution


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Sobolev
open TemperedDistribution MeasureTheory FourierTransform LineDeriv
open scoped SchwartzMap ENNReal ContDiff
noncomputable section
set_option linter.unusedSectionVars false
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
namespace GroundTheory.Automorphic.Sobolev
theorem _root_.solution (t : ℝ) : MemSobolev t 2 (0 : 𝓢'(E, ℂ)) := by
  have := SobolevSpace.memSobolev_toDistribution (0 : SobolevSpace E ℂ t)
  rwa [SobolevSpace.toDistribution_zero] at this
end GroundTheory.Automorphic.Sobolev
