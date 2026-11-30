-- Prove2me | solution 1 for RMT.exists_centeredMatrixBilinearNet
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:54:29.343458+00:00
-- url     : https://prove2.me/submissions/dc7177b3-7f2c-49e5-83a9-3c1411d55964

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic
import Theorems.hex_fa.hex_1d.Thm_RMT_randomMatrix_apply
import Theorems.hex_99.hex_ae.Thm_RMT_norm_eq_one_of_mem_euclideanUnitSphere
import Theorems.hex_64.hex_79.Thm_HansonWright_coordinateMask_apply
import Theorems.hex_87.hex_4e.Thm_HansonWright_randomVector_apply
import Theorems.hex_a1.hex_cb.Thm_HansonWright_subtypeMask_apply
import Theorems.hex_d5.hex_f8.Thm_euclideanBall_nonempty
import Theorems.hex_d2.hex_ff.Thm_exists_enet_subset_from_half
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
theorem _root_.solution {m n : ℕ} {ε : ℝ} (hε : 0 < ε) :
    ∃ N : CenteredMatrixBilinearNet m n ε,
      (N.domainNet.card : WithTop ℕ) ≤
        coveringNumber (ε / 2) (euclideanBall 1 : Set (EuclideanSpace ℝ (Fin n))) ∧
      (N.codomainNet.card : WithTop ℕ) ≤
        coveringNumber (ε / 2) (euclideanBall 1 : Set (EuclideanSpace ℝ (Fin m))) := by
  obtain ⟨domainNet, hdomain_net_ball, hdomain_subset, hdomain_card⟩ :=
    exists_enet_subset_from_half (A := EuclideanSpace ℝ (Fin n)) (eps := ε)
      (s := (euclideanBall 1 : Set (EuclideanSpace ℝ (Fin n)))) hε
      (euclideanBall_totallyBounded (ι := Fin n) 1)
      (euclideanBall_nonempty (ι := Fin n) (by norm_num : (0 : ℝ) ≤ 1))
  obtain ⟨codomainNet, hcodomain_net_ball, hcodomain_subset, hcodomain_card⟩ :=
    exists_enet_subset_from_half (A := EuclideanSpace ℝ (Fin m)) (eps := ε)
      (s := (euclideanBall 1 : Set (EuclideanSpace ℝ (Fin m)))) hε
      (euclideanBall_totallyBounded (ι := Fin m) 1)
      (euclideanBall_nonempty (ι := Fin m) (by norm_num : (0 : ℝ) ≤ 1))
  refine ⟨
    { domainNet := domainNet
      codomainNet := codomainNet
      domain_isNet := ?_
      codomain_isNet := ?_
      domain_subset_unitBall := ?_
      codomain_subset_unitBall := ?_ },
    hdomain_card, hcodomain_card⟩
  · intro x hx
    exact hdomain_net_ball (by
      have hxnorm := norm_eq_one_of_mem_euclideanUnitSphere hx
      simpa [euclideanBall, Metric.mem_closedBall, dist_eq_norm] using hxnorm.le)
  · intro y hy
    exact hcodomain_net_ball (by
      have hynorm := norm_eq_one_of_mem_euclideanUnitSphere hy
      simpa [euclideanBall, Metric.mem_closedBall, dist_eq_norm] using hynorm.le)
  · simpa [euclideanUnitBall, euclideanBall] using hdomain_subset
  · simpa [euclideanUnitBall, euclideanBall] using hcodomain_subset
end RMT
