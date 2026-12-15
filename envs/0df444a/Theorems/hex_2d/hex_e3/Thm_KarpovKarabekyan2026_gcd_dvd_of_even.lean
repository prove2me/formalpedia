-- Prove2me | Theorems.hex_2d.hex_e3.Thm_KarpovKarabekyan2026_gcd_dvd_of_even
-- name    : KarpovKarabekyan2026.gcd_dvd_of_even
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T16:12:57.250902+00:00
-- url     : https://prove2.me/theorems/2de3d356-5024-5352-a994-2784ca95703a
-- title:
--   Corollary 1 arithmetic: for even n, gcd(L) always divides nS
-- statement:
--   For every even n and every list L, gcd(L) divides n m(m+1)/2.
-- source:
--   A. Karpov and D. Karabekyan, A Proof of the Kelly-Qi Conjecture on the Range of Borda's Rule, arXiv:2612.15764 (2026), Proof of Corollary 1, case 1

import Definitions.hex_47.hex_28.Def_KarpovKarabekyan2026_Defs
import Mathlib

namespace KarpovKarabekyan2026

open Finset

theorem gcd_dvd_of_even (n : ℕ) (hn : Even n) (L : List ℕ) :
    listGcd L ∣ n * (L.sum * (L.sum + 1) / 2) := by
  sorry

end KarpovKarabekyan2026
