-- Prove2me | solution 1 for RMT.inner_randomMatrix_hasSubgaussianMGF_of_norm_le_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:59:47.658381+00:00
-- url     : https://prove2.me/submissions/db267f94-169c-456a-8c92-75df66f21ad0

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic
import Theorems.hex_1a.hex_93.Thm_RMT_inner_randomMatrix_hasSubgaussianMGF
import Theorems.hex_24.hex_82.Thm_HansonWright_hasSubgaussianMGF_mono_param
import Theorems.hex_ab.hex_de.Thm_hasSubgaussianMGF_mono_param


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
    {x : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin m)}
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    HasSubgaussianMGF
      (fun ω => inner ℝ ((randomMatrix A ω).toEuclideanLin x) y)
      ⟨K ^ 2, sq_nonneg K⟩ μ := by
  have h :=
    inner_randomMatrix_hasSubgaussianMGF (A := A) (μ := μ) (K := K)
      h_indep hA_subG x y
  refine HansonWright.hasSubgaussianMGF_mono_param h ?_
  change K ^ 2 * ‖x‖ ^ 2 * ‖y‖ ^ 2 ≤ K ^ 2
  have hx2 : ‖x‖ ^ 2 ≤ 1 := by
    nlinarith [norm_nonneg x, hx]
  have hy2 : ‖y‖ ^ 2 ≤ 1 := by
    nlinarith [norm_nonneg y, hy]
  have hxy : ‖x‖ ^ 2 * ‖y‖ ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg ‖x‖, sq_nonneg ‖y‖, hx2, hy2]
  calc
    K ^ 2 * ‖x‖ ^ 2 * ‖y‖ ^ 2 = K ^ 2 * (‖x‖ ^ 2 * ‖y‖ ^ 2) := by ring
    _ ≤ K ^ 2 * 1 := mul_le_mul_of_nonneg_left hxy (sq_nonneg K)
    _ = K ^ 2 := by ring
end RMT
