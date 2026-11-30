-- Prove2me | Theorems.hex_43.hex_16.Thm_RMT_HasIndependentMeanZeroSubGaussianUpperTriangle_finite_psi2
-- name    : RMT.HasIndependentMeanZeroSubGaussianUpperTriangle.finite_psi2
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:28:02.175469+00:00
-- url     : https://prove2.me/theorems/43160521-9f2c-56af-91c8-f97ea49df9fa
-- title:
--   Has Independent Mean Zero Sub Gaussian Upper Triangle: finite psi2
-- statement:
--   The Has Independent Mean Zero Sub Gaussian Upper Triangle construction uses the finite psi2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L2568-L2577
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L2568-L2577

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators NNReal Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]

theorem RMT.HasIndependentMeanZeroSubGaussianUpperTriangle.finite_psi2 {n : ℕ}
    {A : Fin n → Fin n → Ω → ℝ} {μ : Measure Ω}
    (hA : HasIndependentMeanZeroSubGaussianUpperTriangle A μ) (i j : Fin n) :
    HasFiniteSubGaussianPsi2Norm (A i j) μ := by sorry
