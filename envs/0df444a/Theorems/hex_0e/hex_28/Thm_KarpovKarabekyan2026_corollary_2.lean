-- Prove2me | Theorems.hex_0e.hex_28.Thm_KarpovKarabekyan2026_corollary_2
-- name    : KarpovKarabekyan2026.corollary_2
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T15:56:08.440572+00:00
-- url     : https://prove2.me/theorems/0e281957-56c4-5d12-9ed4-22b6e77e80d4
-- title:
--   Corollary 2: the range of Borda's rule depends on n only through its parity (open)
-- statement:
--   For n, n' >= 2 of the same parity and L of positive integers with sum >= 2, L is attainable with n voters iff it is attainable with n' voters.
-- source:
--   A. Karpov and D. Karabekyan, A Proof of the Kelly-Qi Conjecture on the Range of Borda's Rule, arXiv:2612.15764 (2026), Corollary 2

import Definitions.hex_47.hex_28.Def_KarpovKarabekyan2026_Defs
import Mathlib

namespace KarpovKarabekyan2026

open Finset

theorem corollary_2 (n n' : ℕ) (hn : 2 ≤ n) (hn' : 2 ≤ n') (hpar : n % 2 = n' % 2) (L : List ℕ)
    (hpos : ∀ x ∈ L, 0 < x) (hm : 2 ≤ L.sum) : Attainable n L ↔ Attainable n' L := by
  sorry

end KarpovKarabekyan2026
