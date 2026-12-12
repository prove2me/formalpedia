-- Prove2me | solution 1 for ImmanantMatching.exact_jacobi_index_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:53:56.32345+00:00
-- url     : https://prove2.me/submissions/aa22beb7-34ba-4dfa-9dc9-4c2e67dc5bea

import Definitions.hex_57.hex_0f.Def_ImmanantMatching_9Z9V4G

open ImmanantMatching

theorem solution (s w : Nat) (hs : s ≥ 1) :
    twoB2 s w = (2 * w + 2 * s - 1) + 2 * jacobiIndex s := by
  cases s with
  | zero => omega
  | succ s' =>
    unfold twoB2 stMatch stSize coreSize jacobiIndex
    simp only []
    have h4 : s' = 4 * (s' / 4) + s' % 4 := (Nat.div_add_mod s' 4).symm
    have hrem : s' % 4 = 0 ∨ s' % 4 = 1 ∨ s' % 4 = 2 ∨ s' % 4 = 3 := by omega
    rcases hrem with h | h | h | h
    · have hs' : s' = 4 * (s' / 4) := by omega
      generalize s' / 4 = q at hs'
      subst hs'
      have hc : (4 * q + 1) * (4 * q + 1 + 1) / 2 = 8 * q * q + 6 * q + 1 := by
        have : (4 * q + 1) * (4 * q + 1 + 1) = 2 * (8 * q * q + 6 * q + 1) := by grind
        omega
      have hr : (4 * q) * (4 * q - 1) / 4 = 4 * q * q - q := by
        cases q with
        | zero => decide
        | succ q' =>
          have : (4 * (q' + 1)) * (4 * (q' + 1) - 1) = 4 * (4 * (q' + 1) * (q' + 1) - (q' + 1)) := by
            have hge : 4 * (q' + 1) ≥ 1 := by omega
            grind
          omega
      have hq : 4 * q * q ≥ q := by
        cases q with
        | zero => omega
        | succ q' =>
          have hsq : (q' + 1) * (q' + 1) ≥ 1 * (q' + 1) := Nat.mul_le_mul_right (q' + 1) (by omega)
          have h4mul : 4 * (q' + 1) * (q' + 1) = 4 * ((q' + 1) * (q' + 1)) := by grind
          omega
      have h8 : 8 * q * q = 2 * (4 * q * q) := by grind
      have hdiv2 : (8 * q * q + 6 * q + 1 + 2 * w) / 2 = 4 * q * q + 3 * q + w := by omega
      rw [hc, hr, hdiv2]
      omega
    · have hs' : s' = 4 * (s' / 4) + 1 := by omega
      generalize s' / 4 = q at hs'
      subst hs'
      have hc : (4 * q + 1 + 1) * (4 * q + 1 + 1 + 1) / 2 = 8 * q * q + 10 * q + 3 := by
        have : (4 * q + 1 + 1) * (4 * q + 1 + 1 + 1) = 2 * (8 * q * q + 10 * q + 3) := by grind
        omega
      have hr : (4 * q + 1) * (4 * q + 1 - 1) / 4 = 4 * q * q + q := by
        have : (4 * q + 1) * (4 * q + 1 - 1) = 4 * (4 * q * q + q) := by grind
        omega
      have h8 : 8 * q * q = 2 * (4 * q * q) := by grind
      have hdiv2 : (8 * q * q + 10 * q + 3 + 2 * w) / 2 = 4 * q * q + 5 * q + 1 + w := by omega
      rw [hc, hr, hdiv2]
      omega
    · have hs' : s' = 4 * (s' / 4) + 2 := by omega
      generalize s' / 4 = q at hs'
      subst hs'
      have hc : (4 * q + 2 + 1) * (4 * q + 2 + 1 + 1) / 2 = 8 * q * q + 14 * q + 6 := by
        have : (4 * q + 2 + 1) * (4 * q + 2 + 1 + 1) = 2 * (8 * q * q + 14 * q + 6) := by grind
        omega
      have hr : (4 * q + 2) * (4 * q + 2 - 1) / 4 = 4 * q * q + 3 * q := by
        have : (4 * q + 2) * (4 * q + 2 - 1) = 4 * (4 * q * q + 3 * q) + 2 := by grind
        omega
      have h8 : 8 * q * q = 2 * (4 * q * q) := by grind
      have hdiv2 : (8 * q * q + 14 * q + 6 + 2 * w) / 2 = 4 * q * q + 7 * q + 3 + w := by omega
      rw [hc, hr, hdiv2]
      omega
    · have hs' : s' = 4 * (s' / 4) + 3 := by omega
      generalize s' / 4 = q at hs'
      subst hs'
      have hc : (4 * q + 3 + 1) * (4 * q + 3 + 1 + 1) / 2 = 8 * q * q + 18 * q + 10 := by
        have : (4 * q + 3 + 1) * (4 * q + 3 + 1 + 1) = 2 * (8 * q * q + 18 * q + 10) := by grind
        omega
      have hr : (4 * q + 3) * (4 * q + 3 - 1) / 4 = 4 * q * q + 5 * q + 1 := by
        have : (4 * q + 3) * (4 * q + 3 - 1) = 4 * (4 * q * q + 5 * q + 1) + 2 := by grind
        omega
      have h8 : 8 * q * q = 2 * (4 * q * q) := by grind
      have hdiv2 : (8 * q * q + 18 * q + 10 + 2 * w) / 2 = 4 * q * q + 9 * q + 5 + w := by omega
      rw [hc, hr, hdiv2]
      omega
