-- Prove2me | solution 1 for UpperTheory.V.Ws.Pp.adj_mul_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T00:26:48.805619+00:00
-- url     : https://prove2.me/submissions/54eefb49-9af2-4a35-be85-d459b0eab5e0

import Definitions.hex_79.hex_b6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_SymplecticIwahori_OfMap
import Definitions.hex_70.hex_64.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_SgnMulSelf
import Definitions.hex_bf.hex_02.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_SymplecticIwahori_AdjMulSelf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.V.GradeZeroInterpolatingElement
open UpperTheory UpperTheory.V UpperTheory.V.Ws UpperTheory.V.Ws.Pp
variable {R : Type} [CommRing R]
namespace UpperTheory.V.Ws.Pp
theorem _root_.solution {u : M4 R} (h : IsGSp 1 u) : adj u * u = 1 := h.trans (one_smul _ _)
end UpperTheory.V.Ws.Pp
