-- Prove2me | solution 2 for GlobalTheory.SwapSlice.swapNeg_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:37:44.121797+00:00
-- url     : https://prove2.me/submissions/eba1d745-f4b0-4792-af54-636a66d601a8

import Mathlib
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_f5.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SwapNegApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SwapSlice
open GlobalTheory.WeilM
variable {k κ Y : Type}
theorem solution [Neg Y] (Z : Y × Y) : swapNeg Z = (-Z.2, -Z.1) := by 
  rfl
