-- Prove2me | solution 2 for QuantumImmunology.T18_klein_hadamard_dephasing_d2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T22:55:45.902704+00:00
-- url     : https://prove2.me/submissions/f406a4fb-6757-45ac-b095-3c7df173745a

import Theorems.hex_85.hex_80.Thm_QuantumImmunology_sq_nonneg

open QuantumImmunology

theorem solution (_a _d b c : Int) :
    -- rho^{-1} * det = [[d, -(b+ic)], [-(b-ic), a]], Pi(rho) - rho = [[0, -(b+ic)], [-(b-ic), 0]]
    -- Tr(adj(rho) * (Pi(rho) - rho)) = (-(b+ic))*(-(b-ic)) + (-(b-ic))*(-(b+ic)) = 2*(b^2 + c^2) >= 0
    0 ≤ 2 * (b * b + c * c) := by
  have hb := sq_nonneg b
  have hc := sq_nonneg c
  omega
