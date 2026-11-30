-- Prove2me | solution 1 for RMT.MatrixBilinearNet.exists_codomain_near
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:30:24.406941+00:00
-- url     : https://prove2.me/submissions/e2cf7240-8da2-48ce-b62a-fc9c5d9c42c8

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic
import Theorems.hex_fa.hex_1d.Thm_RMT_randomMatrix_apply
import Theorems.hex_64.hex_79.Thm_HansonWright_coordinateMask_apply
import Theorems.hex_87.hex_4e.Thm_HansonWright_randomVector_apply
import Theorems.hex_a1.hex_cb.Thm_HansonWright_subtypeMask_apply
attribute [local simp] HansonWright.coordinateMask_apply
attribute [local simp] HansonWright.randomVector_apply
attribute [local simp] HansonWright.subtypeMask_apply


attribute [local simp] RMT.randomMatrix_apply

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators NNReal Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
omit [MeasurableSpace Ω]
namespace RMT
namespace MatrixBilinearNet
theorem _root_.solution {m n : ℕ} {ε : ℝ}
    (N : MatrixBilinearNet m n ε) {y : EuclideanSpace ℝ (Fin m)}
    (hy : y ∈ euclideanUnitSphere m) :
    ∃ y₀ ∈ N.codomainNet, ‖y - y₀‖ ≤ ε := by
  obtain ⟨y₀, hy₀, hball⟩ := Set.mem_iUnion₂.mp (N.codomain_isNet hy)
  exact ⟨y₀, hy₀, by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hball⟩
end MatrixBilinearNet
end RMT
