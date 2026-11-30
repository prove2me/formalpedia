-- Prove2me | solution 1 for GlobalTheory.T.continuous_right_convolution_bounded_integrable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:47:40.39917+00:00
-- url     : https://prove2.me/submissions/963cc18b-b283-4767-970f-667c727c237a

import Mathlib
import Definitions.hex_36.hex_06.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousRightConvolutionBoundedIntegrable
import Definitions.hex_22.hex_64.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousRightConvolutionBoundedIntegrableStatement
import Theorems.hex_2f.hex_b8.Thm_GlobalTheory_conv_right_continuous


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {H : Subgroup G} (m : Measure H) (α : H → ℂ), Integrable α m → ∀ (φ : G → ℂ), Continuous φ → ∀ B : ℝ, (∀ g, ‖φ g‖ ≤ B) → Continuous (fun x => ∫ h, α h * φ (x * (h : G)) ∂m) := by
  first | exact @GlobalTheory.conv_right_continuous | exact GlobalTheory.conv_right_continuous | (intros; apply GlobalTheory.conv_right_continuous <;> assumption)
end _root_.GlobalTheory.T
