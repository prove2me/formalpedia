-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__Ur_ext_inj_7513d5448d13
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T13:46:39.93195+00:00
-- url     : https://prove2.me/submissions/ee1da298-739a-4dd0-bb98-158d2aac36f6

import Mathlib
import Definitions.hex_3f.hex_90.Def_Formalism_LocalRingCardinality_SpanPowerMembership_UrRing

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.Ur
open Polynomial IsLocalRing
variable {C : Type} [NontriviallyNormedField C] [IsUltrametricDist C]
variable (M : Subfield C)
variable {M} {π : C} (hπ : π ∈ M) (h0 : π ≠ 0) (h1 : ‖π‖ < 1) (hD : Disc M π)
variable (M) (ζ : C)
namespace Formalism.BasicNotions.Examples₂.Ur
theorem _root_.solution : Function.Injective (algebraMap (ball M) (ball (ext M ζ))) :=
  fun _ _ h => Subtype.ext (congrArg (fun t : ball (ext M ζ) => (t : C)) h)
end Formalism.BasicNotions.Examples₂.Ur
