-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RCalc.unitary_mem_GLs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T16:12:16.430464+00:00
-- url     : https://prove2.me/submissions/27f0647d-6841-430b-a99e-359144bf9883

import Mathlib
import Definitions.hex_d3.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjSingleApply
import Definitions.hex_ea.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryMemGLs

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
open scoped ContDiff ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RCalc
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
namespace GlobalTheory.CompanionTheory.RCalc
theorem _root_.solution (k : Matrix.unitaryGroup (Fin n) ℂ) : k.1 ∈ GLs n := by
  have h : k.1 * star k.1 = 1 := (Matrix.mem_unitaryGroup_iff).mp k.2
  have := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_one] at this
  exact left_ne_zero_of_mul_eq_one this
end GlobalTheory.CompanionTheory.RCalc
