-- Prove2me | solution 3 for GlobalTheory.IntComb.dotForm_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:20:59.433757+00:00
-- url     : https://prove2.me/submissions/4018db82-12d9-47d7-848f-4170a541bfa8

import Mathlib
import Definitions.hex_f5.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeInvariantDistributionCharacters
import Definitions.hex_01.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodicTemperedDistPoisson
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical
open GlobalTheory GlobalTheory.IntComb
theorem solution (n : ℕ) (x y : Fin n → ℝ) : dotForm n x y = ∑ i, x i * y i := by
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
  | (try unfold dotForm; first | rfl | simp_all | ring | omega | grind | aesop)
