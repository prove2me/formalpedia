-- Prove2me | solution 1 for QuantumEcology.T32_hadamard_tetrahedron_orthogonality
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T11:19:59.415432+00:00
-- url     : https://prove2.me/submissions/b68be767-7741-4f55-a45c-7b10900f0f70

import Mathlib.Tactic

theorem solution :
    ((1 : Int)*1 + 1*1 + 1*1 + 1*1 = 4) ∧
    ((1 : Int)*1 + 1*1 + 1*(-1) + 1*(-1) = 0) ∧
    ((1 : Int)*1 + 1*(-1) + 1*1 + 1*(-1) = 0) ∧
    ((1 : Int)*1 + 1*(-1) + 1*(-1) + 1*1 = 0) ∧
    ((1 : Int)*1 + 1*(-1) + (-1)*1 + (-1)*(-1) = 0) ∧
    ((1 : Int)*1 + 1*(-1) + (-1)*(-1) + (-1)*1 = 0) ∧
    ((1 : Int)*1 + (-1)*(-1) + 1*(-1) + (-1)*1 = 0) := by decide
