-- Prove2me | solution 1 for RMT.inner_randomMatrix_hasSubgaussianMGF_explicit
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:57:56.113326+00:00
-- url     : https://prove2.me/submissions/84d6a2b9-5cf8-4d4f-89cf-703d97955da1

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic
import Theorems.hex_fa.hex_1d.Thm_RMT_randomMatrix_apply
import Theorems.hex_db.hex_68.Thm_RMT_inner_randomMatrix_eq_sum_entries
import Theorems.hex_64.hex_79.Thm_HansonWright_coordinateMask_apply
import Theorems.hex_10.hex_63.Thm_HansonWright_hasSubgaussianMGF_finset_sum_const_mul_of_iIndepFun
import Theorems.hex_87.hex_4e.Thm_HansonWright_randomVector_apply
import Theorems.hex_a1.hex_cb.Thm_HansonWright_subtypeMask_apply
import Theorems.hex_c9.hex_85.Thm_IsSubGaussianProcess_symm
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
theorem _root_.solution {m n : ℕ}
    {A : Fin m → Fin n → Ω → ℝ} {μ : Measure Ω} {K : ℝ}
    (h_indep : iIndepFun (fun p : Fin m × Fin n => A p.1 p.2) μ)
    (hA_subG : ∀ i j, HasSubgaussianMGF (A i j) ⟨K ^ 2, sq_nonneg K⟩ μ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    HasSubgaussianMGF
      (fun ω => inner ℝ ((randomMatrix A ω).toEuclideanLin x) y)
      (∑ p : Fin m × Fin n,
        Real.toNNReal ((x p.2 * y p.1) ^ 2) *
          Real.toNNReal (K ^ 2)) μ := by
  let cK : ℝ≥0 := Real.toNNReal (K ^ 2)
  have hcK : cK = (⟨K ^ 2, sq_nonneg K⟩ : ℝ≥0) := by
    ext
    exact Real.coe_toNNReal (K ^ 2) (sq_nonneg K)
  have hA_subG' :
      ∀ p ∈ (Finset.univ : Finset (Fin m × Fin n)),
        HasSubgaussianMGF (fun ω => A p.1 p.2 ω) cK μ := by
    intro p _
    rw [hcK]
    exact hA_subG p.1 p.2
  have hsum :=
    HansonWright.hasSubgaussianMGF_finset_sum_const_mul_of_iIndepFun
      (μ := μ) h_indep (s := Finset.univ) hA_subG'
      (fun p : Fin m × Fin n => x p.2 * y p.1)
  refine hsum.congr (ae_of_all _ fun ω => ?_)
  simpa using (inner_randomMatrix_eq_sum_entries A ω x y).symm
end RMT
