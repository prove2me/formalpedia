-- Prove2me | solution 1 for DualFramesAlt.BlockProductRing.mk_eq_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T16:24:05.258608+00:00
-- url     : https://prove2.me/submissions/7ecd2f09-4a98-416a-8a25-7da048995d4e

import Mathlib
import Definitions.hex_04.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_EigenRingInvariants
import Definitions.hex_73.hex_5c.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_BlockProductRing

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DualFramesAlt DualFramesAlt.BlockProductRing
open PowerSeries
namespace DualFramesAlt.BlockProductRing
theorem _root_.solution {O : Type*} [CommRing O] {y : O} {F G : PowerSeries O} (h : F - G ∈ DualFramesAlt.eigenRingInvariants.Ia y) :
    Ideal.Quotient.mk (DualFramesAlt.eigenRingInvariants.Ia y) F = Ideal.Quotient.mk (DualFramesAlt.eigenRingInvariants.Ia y) G :=
  Ideal.Quotient.eq.mpr h
end DualFramesAlt.BlockProductRing
