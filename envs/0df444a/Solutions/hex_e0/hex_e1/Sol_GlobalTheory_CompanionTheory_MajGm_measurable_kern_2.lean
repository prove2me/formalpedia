-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.MajGm.measurable_kern
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:07:27.571548+00:00
-- url     : https://prove2.me/submissions/d60cfdbe-82af-4044-b7ad-0123ffd9f0d8

import Mathlib
import Definitions.hex_d2.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Kern
import Definitions.hex_8f.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralMajorantLePowNeg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GlobalTheory.CompanionTheory.MajC Ad3.K.LC Ad3.K.LC.B
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MajGm
theorem solution (s T : ℝ) : Measurable (kern s T) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold kern; first | fun_prop | continuity | measurability | simp_all | aesop)
