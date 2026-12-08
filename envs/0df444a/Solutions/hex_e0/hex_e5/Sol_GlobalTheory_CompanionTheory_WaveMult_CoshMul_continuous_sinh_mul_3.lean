-- Prove2me | solution 3 for GlobalTheory.CompanionTheory.WaveMult.CoshMul.continuous_sinh_mul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:30:31.117146+00:00
-- url     : https://prove2.me/submissions/04880926-277e-4ce0-97f6-da13aa083297

import Mathlib
import Definitions.hex_10.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_WaveSt
import Definitions.hex_4a.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsMultOfFintype
import Definitions.hex_23.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoshTransformConvolution
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset
open scoped ContDiff ComplexConjugate InnerProductSpace
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC
open GlobalTheory.CompanionTheory.WaveMult
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveMult GlobalTheory.CompanionTheory.WaveMult.CoshMul
theorem solution (a : ℂ) : Continuous (fun s : ℝ => Complex.sinh ((s : ℂ) * a)) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
