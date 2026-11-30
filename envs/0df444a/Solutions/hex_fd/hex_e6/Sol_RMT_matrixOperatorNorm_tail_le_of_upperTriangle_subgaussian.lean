-- Prove2me | solution 1 for RMT.matrixOperatorNorm_tail_le_of_upperTriangle_subgaussian
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:03:03.79817+00:00
-- url     : https://prove2.me/submissions/932ccf60-1ef6-44be-8ddb-808794ad7d0d

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic
import Theorems.hex_36.hex_dc.Thm_RMT_exists_quarter_centeredMatrixBilinearNet
import Theorems.hex_38.hex_a7.Thm_RMT_centeredMatrixBilinearNet_domain_card_le_seventeen_pow
import Theorems.hex_72.hex_2e.Thm_RMT_matrixOperatorNorm_tail_of_quarter_centered_quadratic_net

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators NNReal Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
namespace RMT
theorem _root_.solution {n : ℕ} (hn : 0 < n)
    {A : Fin n → Fin n → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ] {K u : ℝ}
    (hA_symm : ∀ ω, (randomMatrix A ω).IsSymm)
    (h_repr : ∀ ω x,
      inner ℝ ((randomMatrix A ω).toEuclideanLin x) x =
        ∑ p : UpperTriangleIndex n,
          upperTriangleQuadraticCoeff x p * A p.val.1 p.val.2 ω)
    (hK : 0 < K)
    (h_indep : iIndepFun (fun p : UpperTriangleIndex n => A p.val.1 p.val.2) μ)
    (hA_subG : ∀ p : UpperTriangleIndex n,
      HasSubgaussianMGF (A p.val.1 p.val.2) ⟨K ^ 2, sq_nonneg K⟩ μ)
    (hu : 0 < u) :
    (μ {ω | 2 * u < matrixOperatorNorm (randomMatrix A ω)}).toReal ≤
      2 * 17 ^ n * exp (-u ^ 2 / (8 * K ^ 2)) := by
  obtain ⟨N, hN_domain, _hN_codomain⟩ := exists_quarter_centeredMatrixBilinearNet n n
  have htail :=
    matrixOperatorNorm_tail_of_quarter_centered_quadratic_net
      (A := A) (μ := μ) (K := K) (u := u) N hA_symm h_repr hK h_indep hA_subG hu
  have hcard :=
    centeredMatrixBilinearNet_domain_card_le_seventeen_pow hn N hN_domain
  have hfactor :
      2 * (N.domainNet.card : ℝ) * exp (-u ^ 2 / (8 * K ^ 2)) ≤
        2 * 17 ^ n * exp (-u ^ 2 / (8 * K ^ 2)) := by
    have hleft : 2 * (N.domainNet.card : ℝ) ≤ 2 * 17 ^ n :=
      mul_le_mul_of_nonneg_left hcard (by norm_num : (0 : ℝ) ≤ 2)
    exact mul_le_mul_of_nonneg_right hleft (le_of_lt (exp_pos _))
  exact htail.trans hfactor
end RMT
