-- Prove2me | solution 1 for GroundTheory.Automorphic.Sobolev.smulLeftCLM_delta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:42:42.139987+00:00
-- url     : https://prove2.me/submissions/ee24ef8a-e01b-4b0c-a686-62c6299c82db

import Mathlib
import Definitions.hex_32.hex_b8.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticSolutions
import Definitions.hex_df.hex_1b.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticParametrix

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
theorem _root_.solution (θ : 𝓢(E, ℂ)) (x₀ : E) :
    smulLeftCLM ℂ (θ : E → ℂ) (TemperedDistribution.delta x₀ : 𝓢'(E, ℂ)) =
      θ x₀ • (TemperedDistribution.delta x₀ : 𝓢'(E, ℂ)) := by
  ext φ
  rw [smulLeftCLM_apply_apply, TemperedDistribution.delta_apply, smul_apply,
    TemperedDistribution.delta_apply, SchwartzMap.smulLeftCLM_apply_apply θ.hasTemperateGrowth]
end GroundTheory.Automorphic.Sobolev
