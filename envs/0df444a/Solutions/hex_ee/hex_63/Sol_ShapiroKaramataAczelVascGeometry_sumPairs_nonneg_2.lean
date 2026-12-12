-- Prove2me | solution 2 for ShapiroKaramataAczelVascGeometry.sumPairs_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:14:06.970139+00:00
-- url     : https://prove2.me/submissions/61f86ee1-3918-4d4b-96da-3f54b53faac1

import Definitions.hex_10.hex_59.Def_ShapiroKaramataAczelVascGeometry_9QFTM1
import Theorems.hex_9f.hex_fa.Thm_ShapiroKaramataAczelVascGeometry_sum1_nonneg

open ShapiroKaramataAczelVascGeometry

theorem solution {g : Nat → Nat → Int} :
    ∀ n : Nat, (∀ i j, 1 ≤ i → i < j → j ≤ n → 0 ≤ g i j) → 0 ≤ sumPairs g n
  | 0, _ => by simp [sumPairs]
  | n + 1, h => by
    simp only [sumPairs]
    have h1 := solution n (fun i j hi hij hjn => h i j hi hij (by omega))
    have h2 := sum1_nonneg n (fun i hi1 hin => h i (n + 1) hi1 (by omega) (by omega))
    omega
