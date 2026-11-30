-- Prove2me | solution 1 for Formalism.MainNotions.EmbeddingTypes.lenCol_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T21:08:25.316852+00:00
-- url     : https://prove2.me/submissions/a6a32764-199a-4a31-9adf-d5a833b9a9ae

import Definitions.hex_16.hex_ec.Def_Formalism_SharpRestriction_LevelLetterCocycles_EmbeddingTypes
import Definitions.hex_b5.hex_0a.Def_Formalism_WachLatticeTwists_TheoremNFiveSplit
import Definitions.hex_cd.hex_ed.Def_Formalism_SharpRestriction_LevelLetterCocycles_JumpAndLengthOfAdmitted

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.WeaklyAdmissibleFiltrations Module Formalism.MainNotions.N
open Formalism Formalism.MainNotions Formalism.MainNotions.EmbeddingTypes
namespace Formalism.MainNotions.EmbeddingTypes
theorem _root_.solution (e' j n m : ℕ) (vd h0 : ℚ) (hvd : 0 ≤ vd) (hj : j ≤ n * m) :
    (e' : ℚ) + (j : ℚ) * ((e' : ℚ) + vd) + 2 * vd + h0 ≤
      (e' : ℚ) + (n : ℚ) * (m : ℚ) * ((e' : ℚ) + vd) + 2 * vd + h0 := by
  have hj' : (j : ℚ) ≤ (n : ℚ) * (m : ℚ) := by exact_mod_cast hj
  have hpos : 0 ≤ (e' : ℚ) + vd := add_nonneg (Nat.cast_nonneg _) hvd
  have := mul_le_mul_of_nonneg_right hj' hpos
  linarith
end Formalism.MainNotions.EmbeddingTypes
