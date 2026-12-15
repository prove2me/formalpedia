-- Prove2me | Theorems.hex_3b.hex_e3.Thm_KarpovKarabekyan2026_gcd_dvd_iff_of_odd
-- name    : KarpovKarabekyan2026.gcd_dvd_iff_of_odd
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T16:13:10.086397+00:00
-- url     : https://prove2.me/theorems/3be34cec-9373-5692-8e4e-e069599ce989
-- title:
--   Corollary 1 arithmetic: for odd n, gcd(L) | nS iff an odd entry or all even with even index
-- statement:
--   For odd n and L of positive integers, gcd(L) divides n m(m+1)/2 exactly when some entry is odd, or all entries are even and I(L) is even.
-- source:
--   A. Karpov and D. Karabekyan, A Proof of the Kelly-Qi Conjecture on the Range of Borda's Rule, arXiv:2612.15764 (2026), Proof of Corollary 1, case 2

import Definitions.hex_47.hex_28.Def_KarpovKarabekyan2026_Defs
import Mathlib

namespace KarpovKarabekyan2026

open Finset

theorem gcd_dvd_iff_of_odd (n : ℕ) (hn : Odd n) (L : List ℕ) (hpos : ∀ x ∈ L, 0 < x) :
    listGcd L ∣ n * (L.sum * (L.sum + 1) / 2) ↔
      (∃ x ∈ L, Odd x) ∨ ((∀ x ∈ L, Even x) ∧ Even (index L)) := by
  sorry

end KarpovKarabekyan2026
