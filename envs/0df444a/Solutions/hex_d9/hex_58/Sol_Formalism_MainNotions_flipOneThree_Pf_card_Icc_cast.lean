-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.card_Icc_cast
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T22:11:26.264289+00:00
-- url     : https://prove2.me/submissions/1022002f-b64c-43c0-9516-9ad8859e134b

import Definitions.hex_83.hex_44.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_DensityNumericalFacts
import Definitions.hex_da.hex_75.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_ColumnSpanNumericalFacts

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.CountingSumsFrames
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution (lo hi : ℕ) : (Finset.Icc (lo : ℤ) (hi : ℤ)).card = (Finset.Icc lo hi).card := by
  rw [Int.card_Icc, Nat.card_Icc]
  omega
end Formalism.MainNotions.flipOneThree.Pf
