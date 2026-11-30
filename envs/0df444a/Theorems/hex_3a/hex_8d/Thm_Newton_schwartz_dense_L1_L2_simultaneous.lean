-- Prove2me | Theorems.hex_3a.hex_8d.Thm_Newton_schwartz_dense_L1_L2_simultaneous
-- name    : Newton.schwartz_dense_L1_L2_simultaneous
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-25T01:17:11.841847+00:00
-- url     : https://prove2.me/theorems/3a8dd3d4-ec9a-4c1a-863f-7b9b0e045748
-- title:
--   Newton: schwartz dense L1 L2 simultaneous
-- statement:
--   The Newton construction uses the schwartz dense L1 L2 simultaneous property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/frourios/newton/blob/780b377bed436d905bd76c156cd76bda08b1c786/Newton/Analysis/Distribution/SchwartzDensity.lean#L1294-L1434
-- source:
--   https://github.com/frourios/newton/blob/780b377bed436d905bd76c156cd76bda08b1c786/Newton/Analysis/Distribution/SchwartzDensity.lean#L1294-L1434

import Mathlib.Analysis.Distribution.SchwartzSpace
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Topology.Algebra.Support
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Definitions.hex_43.hex_c1.Def_Newton_Analysis_Convolution_ApproximateIdentity
import Definitions.hex_99.hex_8c.Def_Newton_Analysis_Convolution_Bounds
import Definitions.hex_33.hex_1e.Def_Newton_Analysis_Distribution_SchwartzDensity
set_option autoImplicit false
open MeasureTheory SchwartzMap Complex NNReal
open scoped ENNReal ContDiff Topology Convolution ComplexConjugate
open Newton
variable {n : ℕ}

theorem Newton.schwartz_dense_L1_L2_simultaneous
    (f : (Fin n → ℝ) → ℂ)
    (hf_L1 : MemLp f 1 (volume : Measure (Fin n → ℝ)))
    (hf_L2 : MemLp f 2 (volume : Measure (Fin n → ℝ)))
    {ε : ℝ} (hε : 0 < ε) :
  ∃ φ : 𝓢((Fin n → ℝ), ℂ),
      eLpNorm (fun x => f x - φ x) 1 volume < ENNReal.ofReal ε ∧
      eLpNorm (fun x => f x - φ x) 2 volume < ENNReal.ofReal ε := by sorry
