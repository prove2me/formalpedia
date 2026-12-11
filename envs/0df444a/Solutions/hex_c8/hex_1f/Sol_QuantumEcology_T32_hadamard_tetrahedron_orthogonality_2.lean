-- Prove2me | solution 2 for QuantumEcology.T32_hadamard_tetrahedron_orthogonality
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T11:20:46.967923+00:00
-- url     : https://prove2.me/submissions/3a8feb3a-46d2-48f9-a9e6-ae8d16d84ef4

theorem solution :
    ((1 : Int)*1 + 1*1 + 1*1 + 1*1 = 4) ∧
    ((1 : Int)*1 + 1*1 + 1*(-1) + 1*(-1) = 0) ∧
    ((1 : Int)*1 + 1*(-1) + 1*1 + 1*(-1) = 0) ∧
    ((1 : Int)*1 + 1*(-1) + 1*(-1) + 1*1 = 0) ∧
    ((1 : Int)*1 + 1*(-1) + (-1)*1 + (-1)*(-1) = 0) ∧
    ((1 : Int)*1 + 1*(-1) + (-1)*(-1) + (-1)*1 = 0) ∧
    ((1 : Int)*1 + (-1)*(-1) + 1*(-1) + (-1)*1 = 0) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
