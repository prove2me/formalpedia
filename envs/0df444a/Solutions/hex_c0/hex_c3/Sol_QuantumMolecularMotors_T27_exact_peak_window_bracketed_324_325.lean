-- Prove2me | solution 1 for QuantumMolecularMotors.T27_exact_peak_window_bracketed_324_325
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T07:19:33.189231+00:00
-- url     : https://prove2.me/submissions/eafea162-b552-4c5d-8785-4fbe8379076c

theorem solution :
    360 * 360 * 5 < 805 * 805 ∧ 9000 * 9000 * 5 > 20124 * 20124 := by
  exact ⟨by decide, by decide⟩
