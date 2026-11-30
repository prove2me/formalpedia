-- Prove2me | Theorems.hex_0d.hex_bd.Thm_RMT_matrixOperatorNorm_le_of_centered_quadratic_net
-- name    : RMT.matrixOperatorNorm_le_of_centered_quadratic_net
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:30:51.037681+00:00
-- url     : https://prove2.me/theorems/0dbd24d3-5345-5eaa-ade0-0635df8a5ae0
-- title:
--   RMT: matrix Operator Norm le of centered quadratic net
-- statement:
--   Deterministic net reduction for symmetric operator norms. If a centered `ε`-net of the unit
--   sphere controls all quadratic forms `⟪Ax, x⟫`, then it controls the Euclidean operator norm.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L848-L927
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L848-L927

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

theorem RMT.matrixOperatorNorm_le_of_centered_quadratic_net {n : ℕ} {ε u : ℝ}
    (A : Matrix (Fin n) (Fin n) ℝ) (hA_symm : A.IsSymm)
    (N : CenteredMatrixBilinearNet n n ε) (hε_nonneg : 0 ≤ ε) (hε : 2 * ε < 1)
    (hu : 0 ≤ u)
    (hnet : ∀ x ∈ N.domainNet, |inner ℝ (A.toEuclideanLin x) x| ≤ u) :
    matrixOperatorNorm A ≤ u / (1 - 2 * ε) := by sorry
