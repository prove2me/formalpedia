-- Prove2me | solution 1 for DualFramesAlt.eigenRingInvariants.mk_prod_X_sub_C
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:04:27.06846+00:00
-- url     : https://prove2.me/submissions/a72e2bb9-74b0-420b-bc1a-998b7595e215

import Mathlib
import Definitions.hex_e5.hex_d4.Def_Formalism_PadicSubsetSums_StableGradedCounts_ConcreteDictionaryHolds
import Definitions.hex_cf.hex_f2.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_EigenUniformiser
import Definitions.hex_04.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_EigenRingInvariants
import Theorems.hex_fc.hex_2f.Thm_DualFramesAlt_eigenRingInvariants_mk_X

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DualFramesAlt DualFramesAlt.eigenRingInvariants
open PowerSeries
variable {O : Type*} [CommRing O] [IsLocalRing O] [IsDomain O]
  [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
namespace DualFramesAlt.eigenRingInvariants
theorem _root_.solution (a : O) (T : Finset O) :
    Ideal.Quotient.mk (Ia a) (∏ t ∈ T, (X - C t)) = Ideal.Quotient.mk (Ia a) (C (∏ t ∈ T, (a - t))) := by
  simp only [map_prod, map_sub, mk_X]
end DualFramesAlt.eigenRingInvariants
