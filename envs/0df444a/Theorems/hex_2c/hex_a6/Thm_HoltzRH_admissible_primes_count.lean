-- Prove2me | Theorems.hex_2c.hex_a6.Thm_HoltzRH_admissible_primes_count
-- name    : HoltzRH.admissible_primes_count
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-04T13:08:11.925481+00:00
-- url     : https://prove2.me/theorems/2ca692ba-70c0-5a8b-bc16-7da9f2851589
-- title:
--   Many admissible primes in dyadic intervals
-- statement:
--   **Admissible primes are plentiful.** There is $c > 0$ such that for all sufficiently large $Z$,
--   $$\#\{ d \in (Z, 2Z] : d \text{ prime},\ d \equiv 9239 \pmod{18480} \} \ge \frac{c\, Z}{\log Z}.$$
--   This follows from the prime number theorem in arithmetic progressions (since $\gcd(9239, 18480) = 1$).
-- source:
--   O. Holtz, The Riemann Hypothesis for humans, arXiv:2612.03144, https://arxiv.org/abs/2612.03144, §3 (proof of Theorem 1.1, choice of d); prime number theorem in arithmetic progressions

import Definitions.hex_bb.hex_cc.Def_HoltzRH

namespace HoltzRH
theorem admissible_primes_count :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ Z : ℝ in Filter.atTop,
      c * Z / Real.log Z ≤ ({d : ℕ | Z < d ∧ (d : ℝ) ≤ 2 * Z ∧ IsAdmissible d}.ncard : ℝ) := by
  sorry
end HoltzRH
