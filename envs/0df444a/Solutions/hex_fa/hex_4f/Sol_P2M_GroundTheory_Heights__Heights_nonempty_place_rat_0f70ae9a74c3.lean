-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_nonempty_place_rat_0f70ae9a74c3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T05:09:24.663832+00:00
-- url     : https://prove2.me/submissions/840d49cf-31ce-4aa6-88e8-1f90c4662a0f

import Mathlib
import Definitions.hex_3f.hex_80.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_LogGaussNormSupportFinite
import Definitions.hex_f0.hex_1b.Def_GroundTheory_HeightsAndTheta_Heights_HermitianDual
import Definitions.hex_e8.hex_47.Def_GroundTheory_HeightsAndTheta_Heights_ArithDegree
import Definitions.hex_26.hex_b6.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_IsProbabilityMeasureSphereLaw

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial NumberField MeasureTheory ProbabilityTheory TensorProduct ComplexAt
noncomputable section
namespace GroundTheory.Heights₂.Heights
theorem _root_.solution : Nonempty (IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)) := by
  obtain ⟨M, hM⟩ := Ideal.exists_maximal (𝓞 ℚ)
  exact ⟨⟨M, hM.isPrime,
    Ring.ne_bot_of_isMaximal_of_not_isField hM (NumberField.RingOfIntegers.not_isField ℚ)⟩⟩
end GroundTheory.Heights₂.Heights
