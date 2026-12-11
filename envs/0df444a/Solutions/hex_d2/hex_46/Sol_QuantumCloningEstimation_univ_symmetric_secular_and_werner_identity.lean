-- Prove2me | solution 1 for QuantumCloningEstimation.univ_symmetric_secular_and_werner_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T01:12:06.561951+00:00
-- url     : https://prove2.me/submissions/849a1025-678f-49a6-9868-87a97840bd81

theorem solution (d M : Int) (hd : 2 ≤ d) (hM : 1 ≤ M) :
    let lam_num := d + M - 1
    (M * d = d * (lam_num - (d - 1))) ∧
    (lam_num + M = d + 2 * M - 1) ∧
    (d + 2 * M - 1 ≤ M * (d + 1)) := by
  refine ⟨by grind, by omega, ?_⟩
  have h1 : 0 ≤ (M - 1) * (d - 1) := Int.mul_nonneg (by omega) (by omega)
  have h2 : M * (d + 1) - (d + 2 * M - 1) = (M - 1) * (d - 1) := by grind
  omega
