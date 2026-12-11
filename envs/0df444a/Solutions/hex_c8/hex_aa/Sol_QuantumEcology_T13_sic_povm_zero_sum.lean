-- Prove2me | solution 1 for QuantumEcology.T13_sic_povm_zero_sum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T11:16:23.438381+00:00
-- url     : https://prove2.me/submissions/3cc24dc4-cfe2-4ad0-a3b9-f1ceb906b29c

theorem solution :
    ((1 : Int) + 1 + (-1) + (-1) = 0) ∧
    ((1 : Int) + (-1) + 1 + (-1) = 0) ∧
    ((1 : Int) + (-1) + (-1) + 1 = 0) := by
  refine ⟨by decide, by decide, by decide⟩
