-- Prove2me | solution 2 for ImmanantMatching.two_m_mul_two_b2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:55:03.349249+00:00
-- url     : https://prove2.me/submissions/2c2a5e41-65e3-4a36-8e59-78d4eb42d53f

import Definitions.hex_57.hex_0f.Def_ImmanantMatching_9Z9V4G

open ImmanantMatching

theorem solution (n : Nat) (hn : n ≥ 1) :
    (2 * (n / 2)) * (2 * n - 1 - 2 * (n / 2)) = n * (n - 1) := by
  have hmod : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases hmod with h0 | h1
  · have hn_eq : n = 2 * (n / 2) := by omega
    generalize n / 2 = k at hn_eq
    subst hn_eq
    have hk : k ≥ 1 := by omega
    grind
  · have hn_eq : n = 2 * (n / 2) + 1 := by omega
    generalize n / 2 = k at hn_eq
    subst hn_eq
    grind
