-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.WaveMult.GlTranspose.bco_succ_succ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:53:29.595623+00:00
-- url     : https://prove2.me/submissions/dc3cc5e7-fa13-4662-b820-bdb8a0144fbb

import Mathlib
import Definitions.hex_10.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_WaveSt
import Definitions.hex_4a.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsMultOfFintype
import Definitions.hex_8c.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TrETransposeEqPhiSeq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped ContDiff ComplexConjugate InnerProductSpace
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC
open GlobalTheory.CompanionTheory.WaveMult
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveMult GlobalTheory.CompanionTheory.WaveMult.GlTranspose
variable {n : ℕ} {A : Type} [Ring A]
theorem solution (N : A) (τ : ℕ → A) (m j : ℕ) :
    bco N τ (m + 1) (j + 1) = bco N τ m j + N * bco N τ m (j + 1) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
