-- Prove2me | solution 1 for P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T07:05:53.35263+00:00
-- url     : https://prove2.me/submissions/6f6234ab-7325-48fc-8e36-2735739537de

import Mathlib
import Definitions.hex_3f.hex_5f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_LocalRingsCompletion_IsCharOneOfSubsingleton

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries IsLocalRing
open UpperTheory UpperTheory.V UpperTheory.V.abelian₂
variable {O : Type*} [CommRing O] [IsLocalRing O]
namespace UpperTheory.V.abelian₂
theorem _root_.solution [IsAdicComplete (maximalIdeal O) O] (a : maximalIdeal O) (r : O) : ev a (C r) = r :=
  lift_C _ a r
end UpperTheory.V.abelian₂
