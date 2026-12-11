-- Prove2me | solution 2 for QuantumEpidemiology.T36_rabi_multiwave_witness
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:29:50.067832+00:00
-- url     : https://prove2.me/submissions/f30ba15d-67fd-4097-bcdd-f3922b382852

theorem solution :
    (16 * (2 * 1 + 64) = 1056) ∧
    (5 * 2 * (1 + 64) = 650) ∧
    (1056 > 650) ∧
    (16 > 2 * 5) := by
  refine ⟨by omega, by omega, by omega, by omega⟩
