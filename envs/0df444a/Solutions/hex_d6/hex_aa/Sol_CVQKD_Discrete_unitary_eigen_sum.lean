-- Prove2me | solution 1 for CVQKD.Discrete.unitary_eigen_sum
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:32:49.477533+00:00
-- url     : https://prove2.me/submissions/c616b499-7bf8-4a7f-b73c-330551ca38f0

import Definitions.hex_d4.hex_a2.Def_CVQKD_Discrete_Covariance_Geometric
import Definitions.hex_18.hex_18.Def_CVQKD_Discrete_Covariance_Tilt

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
open CVQKD
open CVQKD.Discrete
variable {I J : Type*} {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [CompleteSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
open CVQKD.Invariant CVQKD.Parallel.Reconciliation
variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [MeasurableSpace X] {μ : Measure X} {n m l : ℕ}
omit [CompleteSpace H]

theorem solution (b : HilbertBasis I ℂ H) (U : H ≃ₗᵢ[ℂ] H)
    (A : H →L[ℂ] H) (f : I → ℝ)
    (he : ∀ i, A (U (b i)) = (f i:ℂ) • U (b i)) (u : H) :
    HasSum (fun k : I => f k * ‖inner ℂ (U (b k)) u‖^2) (inner ℂ u (A u)).re := by
  have ha := A.hasSum (U.toContinuousLinearEquiv.toContinuousLinearMap.hasSum
    (b.hasSum_repr (U.symm u)))
  have ht := Complex.hasSum_re ((innerSL ℂ u).hasSum ha)
  change HasSum (fun k => (inner ℂ u (A (U (b.repr (U.symm u) k • b k)))).re)
    (inner ℂ u (A (U (U.symm u)))).re at ht
  rw [U.apply_symm_apply] at ht
  refine ht.congr_fun (fun k => ?_)
  rw [map_smul,map_smul,he,inner_smul_right,inner_smul_right,b.repr_apply_apply,
    ← U.inner_map_map (b k) (U.symm u),U.apply_symm_apply,← inner_conj_symm u (U (b k)),
    mul_left_comm, Complex.mul_conj,Complex.re_ofReal_mul,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
