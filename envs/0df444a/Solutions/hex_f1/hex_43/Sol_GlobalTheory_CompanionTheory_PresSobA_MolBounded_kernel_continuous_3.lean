-- Prove2me | solution 3 for GlobalTheory.CompanionTheory.PresSobA.MolBounded.kernel_continuous
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:07:47.917528+00:00
-- url     : https://prove2.me/submissions/4d47f224-af89-4560-9fb3-8f4fef88709a

import Mathlib
import Definitions.hex_41.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RwAppend
import Definitions.hex_f0.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MollificationEvaluationContinuous
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Filter Topology
open scoped ContDiff ComplexConjugate InnerProductSpace ZeroAtInfty
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Fc GlobalTheory.CompanionTheory.PresSobA
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PresSobA GlobalTheory.CompanionTheory.PresSobA.MolBounded
open GlobalTheory.CompanionTheory.SobGL.HaarDom
variable {n : ℕ}
theorem solution {φ : Mat n → ℝ} (hφ : Continuous φ) (z : Mat n) :
    Continuous fun u : G n => φ (z * (u⁻¹ : G n).val) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold val; first | fun_prop | continuity | measurability | simp_all | aesop)
