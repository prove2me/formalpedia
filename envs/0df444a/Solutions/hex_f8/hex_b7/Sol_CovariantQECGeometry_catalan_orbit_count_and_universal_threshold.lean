-- Prove2me | solution 1 for CovariantQECGeometry.catalan_orbit_count_and_universal_threshold
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T04:54:57.465904+00:00
-- url     : https://prove2.me/submissions/92726334-5d99-46c6-88f1-88c1192cce78

import Definitions.hex_d1.hex_b2.Def_CovariantQECGeometry_9BFTV5
import Theorems.hex_93.hex_8d.Thm_CovariantQECGeometry_binom_absorption
import Theorems.hex_bf.hex_78.Thm_CovariantQECGeometry_binom_double_step

open CovariantQECGeometry

theorem solution :
    (∀ k : Nat, (k + 1) * binom (2 * k + 1) (k + 1) = (2 * k + 1) * binom (2 * k) k)
    ∧ binom 2 1 / 2 = 1
    ∧ (∀ k : Nat, 2 ≤ k → 2 * (k + 1) ≤ binom (2 * k) k) := by
  refine ⟨?_, by decide, ?_⟩
  · intro k
    simpa [Nat.two_mul] using binom_absorption (2 * k) k
  · intro k hk
    induction k with
    | zero => omega
    | succ m ih =>
        by_cases hm : m = 1
        · subst hm; decide
        · have hm2 : 2 ≤ m := by omega
          have ihm := ih hm2
          have hstep := binom_double_step m (by omega)
          omega
