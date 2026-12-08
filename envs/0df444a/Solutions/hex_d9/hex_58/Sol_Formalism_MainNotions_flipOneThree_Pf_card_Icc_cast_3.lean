-- Prove2me | solution 3 for Formalism.MainNotions.flipOneThree.Pf.card_Icc_cast
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:35:06.605603+00:00
-- url     : https://prove2.me/submissions/e44df5fe-651c-4dcc-a9f3-452f68993fe6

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
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold card; try unfold Finset.Icc; first | rfl | omega | ring | norm_num | simp_all | grind)
