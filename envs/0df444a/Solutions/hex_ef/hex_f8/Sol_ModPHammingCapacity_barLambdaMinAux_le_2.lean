-- Prove2me | solution 2 for ModPHammingCapacity.barLambdaMinAux_le
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:55:30.188674+00:00
-- url     : https://prove2.me/submissions/19e9c7ad-038a-4be7-a537-933a8ff478dd

import Definitions.hex_ed.hex_16.Def_ModPHammingCapacity_9KYBYH

open ModPHammingCapacity

theorem solution (n : Nat) :
    ∀ m k : Nat, 1 ≤ k → k ≤ m → barLambdaMinAux n m ≤ barLambdaP3 n k
  | 0, _, _, hkm => by omega
  | 1, k, hk1, hkm => by
      have hk : k = 1 := by omega
      subst hk; exact Int.le_refl _
  | m + 2, k, hk1, hkm => by
      simp only [barLambdaMinAux, intMin]
      by_cases hcmp : barLambdaMinAux n (m + 1) ≤ barLambdaP3 n (m + 2)
      · simp only [hcmp, ↓reduceIte]
        by_cases heq : k = m + 2
        · subst heq; exact hcmp
        · exact solution n (m + 1) k hk1 (by omega)
      · simp only [hcmp, ↓reduceIte]
        by_cases heq : k = m + 2
        · subst heq; exact Int.le_refl _
        · have ih := solution n (m + 1) k hk1 (by omega)
          have hcmp' : ¬ (barLambdaMinAux n (m + 1) ≤ barLambdaP3 n (m + 2)) := hcmp
          change barLambdaP3 n (m + 2) ≤ barLambdaP3 n k
          omega
