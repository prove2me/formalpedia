-- Prove2me | solution 3 for GlobalTheory.SwapSlice.swapNeg_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:29:13.808223+00:00
-- url     : https://prove2.me/submissions/6af33496-bd53-48ba-863f-3da00218652d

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
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold swapNeg; first | rfl | simp_all | ring | omega | grind | aesop)
