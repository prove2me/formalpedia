-- Prove2me | solution 1 for EigenvalueLocalizationRootGeometry.sumPairs_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:06:08.059188+00:00
-- url     : https://prove2.me/submissions/4552f9d4-7e61-48b6-b86a-371cbd92027c

import Definitions.hex_33.hex_af.Def_EigenvalueLocalizationRootGeometry_8A08AW
import Theorems.hex_64.hex_9e.Thm_EigenvalueLocalizationRootGeometry_sum1_nonneg

open EigenvalueLocalizationRootGeometry

theorem solution {g : Nat → Nat → Int} :
    ∀ n : Nat, (∀ i j, 1 ≤ i → i < j → j ≤ n → 0 ≤ g i j) → 0 ≤ sumPairs g n
  | 0, _ => by simp [sumPairs]
  | n + 1, h => by
    rw [sumPairs]
    have h1 := solution n (fun i j hi hij hjn => h i j hi hij (by omega))
    have h2 := sum1_nonneg n (fun i hi1 hin => h i (n + 1) hi1 (by omega) (by omega))
    omega
