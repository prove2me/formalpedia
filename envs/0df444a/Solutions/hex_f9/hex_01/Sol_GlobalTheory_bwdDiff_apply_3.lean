-- Prove2me | solution 3 for GlobalTheory.bwdDiff_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:37:46.43534+00:00
-- url     : https://prove2.me/submissions/7b21eeae-6c43-4ea4-9dbf-565a75c8f8ac

import Mathlib
import Definitions.hex_05.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsMvPolynomialOfIteratedBackwardDifferenceVa
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open Finset
variable {G M : Type*} [AddCommGroup G] [AddCommGroup M]
theorem solution (g : G) (φ : G → M) (x : G) : bwdDiff g φ x = φ x - φ (x - g) := by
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
  | (try unfold bwdDiff; first | rfl | simp_all | ring | omega | grind | aesop)
