-- Prove2me | solution 1 for RMT.upperTriangleQuadraticForm_net_tail
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:01:50.718894+00:00
-- url     : https://prove2.me/submissions/c9ffe4a4-f34f-49af-838b-ab819a458578

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic
import Theorems.hex_fa.hex_1d.Thm_RMT_randomMatrix_apply
import Theorems.hex_81.hex_e0.Thm_RMT_norm_le_one_of_mem_euclideanUnitBall
import Theorems.hex_65.hex_f0.Thm_RMT_upperTriangleQuadraticForm_tail_of_norm_le_one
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
namespace RMT
theorem _root_.solution {n : ℕ}
    {A : Fin n → Fin n → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ] {K u : ℝ}
    (N : CenteredMatrixBilinearNet n n (1 / 4)) (hK : 0 < K)
    (h_indep : iIndepFun (fun p : UpperTriangleIndex n => A p.val.1 p.val.2) μ)
    (hA_subG : ∀ p : UpperTriangleIndex n,
      HasSubgaussianMGF (A p.val.1 p.val.2) ⟨K ^ 2, sq_nonneg K⟩ μ)
    (hu : 0 < u) :
    (μ (⋃ x ∈ N.domainNet,
      {ω |
        u < |∑ p : UpperTriangleIndex n,
          upperTriangleQuadraticCoeff x p * A p.val.1 p.val.2 ω|})).toReal ≤
      2 * (N.domainNet.card : ℝ) * exp (-u ^ 2 / (8 * K ^ 2)) := by
  let tailEvent : EuclideanSpace ℝ (Fin n) → Set Ω :=
    fun x => {ω |
      u < |∑ p : UpperTriangleIndex n,
        upperTriangleQuadraticCoeff x p * A p.val.1 p.val.2 ω|}
  have htail_each :
      ∀ x ∈ N.domainNet, μ.real (tailEvent x) ≤
        2 * exp (-u ^ 2 / (8 * K ^ 2)) := by
    intro x hx
    have hx_norm : ‖x‖ ≤ 1 :=
      norm_le_one_of_mem_euclideanUnitBall (N.domain_subset_unitBall hx)
    have hmono :
        μ.real (tailEvent x) ≤
          (μ {ω |
            u ≤ |∑ p : UpperTriangleIndex n,
              upperTriangleQuadraticCoeff x p * A p.val.1 p.val.2 ω|}).toReal := by
      refine ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono ?_)
      intro ω hω
      exact le_of_lt (by simpa [tailEvent] using hω)
    exact hmono.trans
      (upperTriangleQuadraticForm_tail_of_norm_le_one
        (A := A) (μ := μ) (K := K) hK h_indep hA_subG hx_norm hu)
  calc
    (μ (⋃ x ∈ N.domainNet,
      {ω |
        u < |∑ p : UpperTriangleIndex n,
          upperTriangleQuadraticCoeff x p * A p.val.1 p.val.2 ω|})).toReal
        = μ.real (⋃ x ∈ N.domainNet, tailEvent x) := by rfl
    _ ≤ ∑ x ∈ N.domainNet, μ.real (tailEvent x) :=
          measureReal_biUnion_finset_le N.domainNet tailEvent
    _ ≤ ∑ x ∈ N.domainNet, 2 * exp (-u ^ 2 / (8 * K ^ 2)) := by
          exact Finset.sum_le_sum fun x hx => htail_each x hx
    _ = (N.domainNet.card : ℝ) * (2 * exp (-u ^ 2 / (8 * K ^ 2))) := by
          simp [nsmul_eq_mul]
    _ = 2 * (N.domainNet.card : ℝ) * exp (-u ^ 2 / (8 * K ^ 2)) := by ring
end RMT
