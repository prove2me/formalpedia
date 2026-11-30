-- Prove2me | solution 1 for P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T07:06:21.949723+00:00
-- url     : https://prove2.me/submissions/4c124ac6-aa59-4add-b894-35b4e37d2e75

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
theorem _root_.solution [IsAdicComplete (maximalIdeal O) O] (a : maximalIdeal O) : ev a X = a :=
  lift_X _ a
end UpperTheory.V.abelian₂
