-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__NZ_twoChar_apply_c50b37c0fad5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T08:36:45.666254+00:00
-- url     : https://prove2.me/submissions/86b16339-0428-44c1-93f8-72f419b9c2a2

import Definitions.hex_fb.hex_54.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowP
import Definitions.hex_ec.hex_d6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowQ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.NZ
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Examples₂
variable {Z V : Type} [CommSemiring Z] [Algebra ℂ Z] [AddCommGroup V] [Module ℂ V]
namespace Formalism.BasicNotions.Examples₂.NZ
theorem _root_.solution (χ1 χ0 : Z →ₐ[ℂ] ℂ) (E : Module.End ℂ V) (hE : E * E = E) (z : Z) :
    twoChar χ1 χ0 E hE z = χ1 z • E + χ0 z • (1 - E) := rfl
end Formalism.BasicNotions.Examples₂.NZ
