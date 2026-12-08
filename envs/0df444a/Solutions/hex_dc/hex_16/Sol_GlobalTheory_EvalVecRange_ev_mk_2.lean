-- Prove2me | solution 2 for GlobalTheory.EvalVecRange.ev_mk
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:19:59.998776+00:00
-- url     : https://prove2.me/submissions/fae789ca-89e1-4484-9f0d-1ce0a069a35d

import Mathlib
import Definitions.hex_54.hex_27.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuotientEigenDifference
import Definitions.hex_7d.hex_fa.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_MultiplicationKernelIdentity
import Definitions.hex_c6.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemAddValuationIntegerRingNormalizedIff
import Definitions.hex_39.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemPolynomialEvalFreeLatticeIffExistsEval
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped NNReal
open GlobalTheory.IndefiniteRowSideFullHecke.MultiplicationKernelIdentity GlobalTheory.HerbrandBridge
open GlobalTheory GlobalTheory.EvalVecRange
theorem solution {C : Type} [Field C] {v : AddValuation C (WithTop ℝ)} {S : Type} [Fintype S]
    [DecidableEq S] (b : S → Int0 v) (s : S) (g : Polynomial (Int0 v)) :
    ev b s (AdjoinRoot.mk _ g) = g.eval (b s) := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold AdjoinRoot.mk; try unfold g.eval; first | rfl | ring | abel | norm_num | simp_all | grind)
