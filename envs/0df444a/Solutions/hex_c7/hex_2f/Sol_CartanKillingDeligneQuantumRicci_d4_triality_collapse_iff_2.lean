-- Prove2me | solution 2 for CartanKillingDeligneQuantumRicci.d4_triality_collapse_iff
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:30:53.621395+00:00
-- url     : https://prove2.me/submissions/16b70ce1-145b-433e-85b4-3111a6220211

theorem solution (n : Int) (hn : n ≥ 4) :
    (2 * (n - 3) = n - 2 ↔ n = 4) ∧
    (-(3 * n - 4) = -2 * (n - 2) * (n - 2) ↔ n = 4) ∧
    (2 * n - 1 = 6 * n - 17 ↔ n = 4) ∧
    (6 * n - 5 = 10 * n - 21 ↔ n = 4) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · omega
  · constructor
    · intro h
      have hfac : (n - 4) * (2 * n - 3) = 2 * (n - 2) * (n - 2) - (3 * n - 4) := by grind
      have hzero : (n - 4) * (2 * n - 3) = 0 := by grind
      rcases Int.mul_eq_zero.mp hzero with h1 | h2
      · omega
      · omega
    · intro h
      subst h
      decide
  · omega
  · omega
