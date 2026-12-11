-- Prove2me | solution 1 for SrgQuantumRicciMasterEquation.mu1_all_srg_exact_law
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T19:55:52.582013+00:00
-- url     : https://prove2.me/submissions/ce31c59e-3029-4225-a238-2a816ae8b51d

theorem solution (v k lam : Int) (hv : v ≥ 5) (hk : k ≥ 2) (hlam : lam ≥ 0) :
    -- Cleared by 4 (mu = 1):
    let f_lam4 := 4 * (lam * lam - lam * lam) + (2 * k + lam) - 4 * k + 4
    let f_m1_4 := 4 * ((-1) * (-1) - lam * (-1)) + (2 * k + lam) - 4 * k + 4
    f_lam4 = 4 - 2 * k + lam ∧
    f_lam4 < f_m1_4 ∧
    f_lam4 * v < lam * v + 4 ∧
    f_lam4 < 2 * k + lam := by
  dsimp only
  have hkv : (2 * k - 4) * v ≥ 0 := Int.mul_nonneg (by omega) (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · omega
  · omega
  · have heq : (lam * v + 4) - (4 * (lam * lam - lam * lam) + (2 * k + lam) - 4 * k + 4) * v = (2 * k - 4) * v + 4 := by grind
    omega
  · omega
