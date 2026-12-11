-- Prove2me | solution 1 for QuantumEcology.T15_sic_povm_pairwise_angle
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T11:16:56.760836+00:00
-- url     : https://prove2.me/submissions/4d964ab9-42b1-42f8-b253-5da04513478c

theorem solution :
    ((1 : Int)*1 + 1*(-1) + 1*(-1) = -1) ∧
    ((1 : Int)*(-1) + 1*1 + 1*(-1) = -1) ∧
    ((1 : Int)*(-1) + 1*(-1) + 1*1 = -1) ∧
    ((1 : Int)*(-1) + (-1)*1 + (-1)*(-1) = -1) ∧
    ((1 : Int)*(-1) + (-1)*(-1) + (-1)*1 = -1) ∧
    ((-1 : Int)*(-1) + 1*(-1) + (-1)*1 = -1) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
