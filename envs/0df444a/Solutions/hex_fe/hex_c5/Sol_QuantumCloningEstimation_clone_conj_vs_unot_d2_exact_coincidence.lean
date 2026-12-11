-- Prove2me | solution 1 for QuantumCloningEstimation.clone_conj_vs_unot_d2_exact_coincidence
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T01:16:06.804089+00:00
-- url     : https://prove2.me/submissions/f9808d06-d8e5-4963-b228-d876567ee2ba

theorem solution (w1 w2 : Int) :
    let d : Int := 2
    (2 * (w1 + w2) + w1 * d = 2 * (w1 + d * w2) + d * (w1 - w2)) ∧
    ((w1 * d) * (w1 * d) + 4 * w2 * (w1 + w2) = d * d * (w1 + w2) * (w1 + w2) - 4 * w1 * w2) := by
  dsimp only
  exact ⟨by omega, by grind⟩
