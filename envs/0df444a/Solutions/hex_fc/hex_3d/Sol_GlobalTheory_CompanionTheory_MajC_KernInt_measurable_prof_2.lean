-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.MajC.KernInt.measurable_prof
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:07:29.77602+00:00
-- url     : https://prove2.me/submissions/f6fb880b-e866-4a7a-973f-c2ea73701f14

import Mathlib
import Definitions.hex_d2.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Kern
import Definitions.hex_4a.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralKernelUniformBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Set GlobalTheory.CompanionTheory.MajC Ad3.K.LC Ad3.K.LC.B
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MajC GlobalTheory.CompanionTheory.MajC.KernInt
theorem solution (s T : ℝ) : Measurable (prof s T) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold prof; first | fun_prop | continuity | measurability | simp_all | aesop)
