-- Prove2me | solution 1 for KStar.Consta.Params.Unif.and
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T02:25:29.845322+00:00
-- url     : https://prove2.me/submissions/01a6acb9-60f9-42f0-93bb-9fafcd7d1930

import Mathlib
import Definitions.hex_a8.hex_ab.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_ExplicitConstants_UniformIffAboveThreshold
import Theorems.hex_10.hex_c6.Thm_KStar_Consta_Params_Unif_mono

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Set
open KStar KStar.Consta
open KStar.Consta.Params
variable (P : Params)
namespace KStar.Consta.Params
namespace Unif
theorem _root_.solution {P : Params} {p r : ℝ → ℝ → Prop} (hp : P.Unif p) (hr : P.Unif r) :
    P.Unif fun X x => p X x ∧ r X x :=
  (Filter.Eventually.and hp hr).mono fun _ hX x hx => ⟨hX.1 x hx, hX.2 x hx⟩
end Unif
end KStar.Consta.Params
