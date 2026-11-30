-- Prove2me | Theorems.hex_32.hex_d5.Thm_RMT_matrixOperatorNorm_le_of_centered_bilinear_net
-- name    : RMT.matrixOperatorNorm_le_of_centered_bilinear_net
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:30:39.377436+00:00
-- url     : https://prove2.me/theorems/32d53afb-2fb4-582e-9aae-d7efc4cd8d6a
-- title:
--   RMT: matrix Operator Norm le of centered bilinear net
-- statement:
--   Deterministic net reduction for rectangular operator norms. If all bilinear forms
--   `⟪Ax, y⟫` are bounded by `u` on a centered `ε`-net of the two unit spheres, then the operator
--   norm is bounded by `u / (1 - 2ε)`.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L692-L777
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L692-L777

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

theorem RMT.matrixOperatorNorm_le_of_centered_bilinear_net {m n : ℕ} {ε u : ℝ}
    (A : Matrix (Fin m) (Fin n) ℝ) (N : CenteredMatrixBilinearNet m n ε)
    (hε_nonneg : 0 ≤ ε) (hε : 2 * ε < 1) (hu : 0 ≤ u)
    (hnet : ∀ x ∈ N.domainNet, ∀ y ∈ N.codomainNet,
      |inner ℝ (A.toEuclideanLin x) y| ≤ u) :
    matrixOperatorNorm A ≤ u / (1 - 2 * ε) := by sorry
