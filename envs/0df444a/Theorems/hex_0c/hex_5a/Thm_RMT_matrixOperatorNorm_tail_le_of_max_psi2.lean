-- Prove2me | Theorems.hex_0c.hex_5a.Thm_RMT_matrixOperatorNorm_tail_le_of_max_psi2
-- name    : RMT.matrixOperatorNorm_tail_le_of_max_psi2
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:32:34.842285+00:00
-- url     : https://prove2.me/theorems/0c5ace6f-3e81-537e-b4a0-0a998ef681ab
-- title:
--   RMT: matrix Operator Norm tail le of max psi2
-- statement:
--   The RMT construction uses the matrix Operator Norm tail le of max psi2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L2610-L2623
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L2610-L2623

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

theorem RMT.matrixOperatorNorm_tail_le_of_max_psi2 {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n)
    {A : Fin m → Fin n → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hA : HasIndependentMeanZeroSubGaussianEntries A μ) {K u : ℝ}
    (hK_def : K = maxMatrixEntrySubGaussianPsi2Norm A μ) (hK : 0 < K) (hu : 0 < u) :
    (μ {ω | 2 * u < matrixOperatorNorm (randomMatrix A ω)}).toReal ≤
      2 * 17 ^ (m + n) * exp (-u ^ 2 / (8 * K ^ 2)) := by sorry
