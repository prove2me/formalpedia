-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FlagBundles_FibreIntegralInvariant_integrable_term_aee91570f89f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T18:02:22.809513+00:00
-- url     : https://prove2.me/submissions/ac71744f-96cd-4416-8b00-3165467a0fad

import Mathlib
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
import Definitions.hex_2a.hex_24.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_PFibreIntegralInvariant

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FlagBundles
open MvPolynomial MeasureTheory
open scoped InnerProductSpace Pointwise
noncomputable section
open GroundTheory.Heights₂.Heights.FlagBundles.FibreIntegralInvariant
namespace GroundTheory.Heights₂.Heights.FlagBundles.FibreIntegralInvariant
theorem _root_.solution
    (hint : Integrable (fun p : Sphere2 × Sphere2 => kernelL ⟪(p.1 : E3), (p.2 : E3)⟫_ℝ)
      pairMeasure) (f : Sphere2 × Sphere2 → ℝ) (hf : Continuous f) :
    Integrable (fun p => kernelL ⟪(p.1 : E3), (p.2 : E3)⟫_ℝ * f p) pairMeasure := by
  let f' : C(Sphere2 × Sphere2, ℝ) := ⟨f, hf⟩
  exact hint.mul_bdd (c := ‖f'‖) hf.aestronglyMeasurable
    (Filter.Eventually.of_forall fun p => f'.norm_coe_le_norm p)
end GroundTheory.Heights₂.Heights.FlagBundles.FibreIntegralInvariant
