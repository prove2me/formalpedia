-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgAds.holomorphy_integral_param
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:03:19.138045+00:00
-- url     : https://prove2.me/submissions/432e78d4-d313-4d79-a48b-2cfdcdb06591

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_e3.hex_12.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_FderivIntegralApplyOfHolomorphicOfDominated
import Definitions.hex_4a.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HolomorphyIntegralParam
import Theorems.hex_36.hex_4b.Thm_GlobalTheory_differentiableOn_integral_of_holomorphic_of_locally_dominated


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open Ad3 Ad3.S
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgAds
namespace GlobalTheory.CompanionTheory.RgAds
theorem _root_.solution : HI := by
  intro X _ m U F hU hmeas hdiff hdom
  refine (GlobalTheory.differentiableOn_integral_of_holomorphic_of_locally_dominated (μ := m)
    (F := fun x s => F s x) hU hmeas (Eventually.of_forall hdiff) ?_).1
  intro s₀ hs₀
  obtain ⟨g, hg, hev⟩ := hdom s₀ hs₀
  exact ⟨{s | ∀ x, ‖F s x‖ ≤ g x}, hev, g, hg, ae_of_all _ fun x s hs => hs x⟩
end GlobalTheory.CompanionTheory.RgAds
