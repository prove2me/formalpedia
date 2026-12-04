-- Prove2me | solution 1 for GlobalTheory.IntegralFractionLift.isIntegral_of_forall
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T15:08:21.608354+00:00
-- url     : https://prove2.me/submissions/044847e7-18ae-4f1c-875d-35087e6dd1df

import Mathlib
import Definitions.hex_dd.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TateUnramifiedOfTorsionUnramified_0b5d84df6035189c
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_3c.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralOfForall

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open scoped Pointwise
open GlobalTheory GlobalTheory.IntegralFractionLift
variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] (V : ValuationSubring Ω)
namespace GlobalTheory.IntegralFractionLift
theorem _root_.solution {x : Ω}
    (h : ∀ U : ValuationSubring Ω, (∀ a ∈ below L V, algebraMap L Ω a ∈ U) → x ∈ U) :
    IsIntegral (below L V) x := by
  by_contra hx
  obtain ⟨U, hU, hxU⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn
    (R := (integralClosure (below L V) Ω).toSubring) (x := x) hx
  exact hxU (h U fun a ha => hU ((integralClosure (below L V) Ω).algebraMap_mem ⟨a, ha⟩))
end GlobalTheory.IntegralFractionLift
