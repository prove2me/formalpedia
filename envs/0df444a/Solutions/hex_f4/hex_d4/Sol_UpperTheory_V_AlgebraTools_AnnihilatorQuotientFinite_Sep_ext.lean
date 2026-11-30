-- Prove2me | solution 1 for UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite.Sep.ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T02:33:23.480455+00:00
-- url     : https://prove2.me/submissions/09a55fd4-cbfa-4478-ba9c-d9004da5e1ae

import Mathlib
import Definitions.hex_5f.hex_5b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HidaCompleteRings_SepIffInjective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.V UpperTheory.V.AlgebraTools UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite
variable {O R K : Type*} [CommRing O] [CommRing R] [CommRing K] [Algebra O R] [Algebra O K]
namespace UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite
namespace Sep
theorem _root_.solution {Y : Set (R →ₐ[O] K)} (h : Sep Y) {a b : R} (hab : ∀ y ∈ Y, y a = y b) : a = b :=
  sub_eq_zero.1 (h _ fun y hy => by rw [map_sub, hab y hy, sub_self])
end Sep
end UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite
