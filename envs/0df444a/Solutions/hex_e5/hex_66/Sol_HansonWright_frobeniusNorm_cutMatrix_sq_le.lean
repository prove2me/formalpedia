-- Prove2me | solution 1 for HansonWright.frobeniusNorm_cutMatrix_sq_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:57:29.231081+00:00
-- url     : https://prove2.me/submissions/47db1185-2b4f-42f7-b8c2-7409083edf29

import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Theorems.hex_ba.hex_89.Thm_HansonWright_frobeniusNormSq_cutMatrix_le
import Theorems.hex_bb.hex_01.Thm_HansonWright_frobeniusNorm_sq

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real
open scoped BigOperators NNReal
noncomputable section
open HansonWright
variable {Ω : Type*} [MeasurableSpace Ω]
namespace HansonWright
theorem _root_.solution {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (s : Finset (Fin n)) :
    frobeniusNorm (cutMatrix A s) ^ 2 ≤ frobeniusNorm A ^ 2 := by
  rw [frobeniusNorm_sq, frobeniusNorm_sq]
  exact frobeniusNormSq_cutMatrix_le A s
end HansonWright
