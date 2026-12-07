-- Prove2me | solution 2 for Formalism.MainNotions.flipOneThree.Pf.card_Icc_cast
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:35:47.073173+00:00
-- url     : https://prove2.me/submissions/8d062d14-f546-41c9-8e0e-61b55ca661fb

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
theorem solution (lo hi : ℕ) : (Finset.Icc (lo : ℤ) (hi : ℤ)).card = (Finset.Icc lo hi).card := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
