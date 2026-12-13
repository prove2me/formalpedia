-- Prove2me | solution 2 for GlobalTheory.UnitaryTheta.formV_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:58:23.883174+00:00
-- url     : https://prove2.me/submissions/40640041-7a8f-4058-83d2-b529bf784ebb

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_08.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsPosHermFormV
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3
open Complex
open scoped BigOperators ComplexConjugate Real
noncomputable section
open GlobalTheory GlobalTheory.UnitaryTheta
theorem solution (D : D7) (T : Tor D) {N N' : ℕ} (z w : VC D N N') :
    formV D T N N' z w = Hf D T z w := by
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
  | (try unfold formV; first | rfl | simp_all | ring | omega | grind | aesop)
