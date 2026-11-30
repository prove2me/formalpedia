-- Prove2me | solution 1 for DualFramesAlt.eigenRingInvariants.val_pos_of_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T11:43:53.502864+00:00
-- url     : https://prove2.me/submissions/b4bc8f1c-6c65-44f8-a88b-11830df363c1

import Mathlib
import Definitions.hex_e5.hex_d4.Def_Formalism_PadicSubsetSums_StableGradedCounts_ConcreteDictionaryHolds
import Definitions.hex_cf.hex_f2.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_EigenUniformiser
import Definitions.hex_04.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_EigenRingInvariants
import Theorems.hex_95.hex_93.Thm_DualFramesAlt_eigenRingInvariants_toZMod_ne_zero_of_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DualFramesAlt DualFramesAlt.eigenRingInvariants
open PowerSeries Formalism.IrreducibleCountingLemmas.WindowSums Classical
variable {l : ℕ} [hl : Fact l.Prime]
namespace DualFramesAlt.eigenRingInvariants
theorem _root_.solution {s : ℕ} (hs : 0 < s) {ω : ℤ_[l]} (hω : ω ^ s = 1) :
    0 < (PadicInt.toZMod ω).val := by
  exact ZMod.val_pos.mpr (toZMod_ne_zero_of_pow hs hω)
end DualFramesAlt.eigenRingInvariants
