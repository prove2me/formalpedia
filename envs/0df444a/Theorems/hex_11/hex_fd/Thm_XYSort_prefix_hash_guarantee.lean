-- Prove2me | Theorems.hex_11.hex_fd.Thm_XYSort_prefix_hash_guarantee
-- name    : XYSort.prefix_hash_guarantee
-- status  : Proved
-- author  : @orz
-- created : 2026-12-15T21:02:29.512924+00:00
-- url     : https://prove2.me/theorems/11fd6ed4-e35d-513e-8894-8cb6e367b900
-- title:
--   Simultaneous correctness of the 40-prime prefix hashes for $X+Y$
-- statement:
--   Fix a positive integer $C$. For sufficiently large $n$ the interval $[n,\lfloor n^{3/2}\rfloor]$ contains primes. Consider any fixed array of $n^2$ nonnegative integers below $2^d$, where $D=d+3\le Cn\lceil\log_2(2n)\rceil$. Take 40 independent uniform primes from the interval, with replacement, and hash each binary prefix by its 40 residues.
--
--   With $D$-bit padding consider both the original array and the array shifted by $\lfloor 2^D/3\rfloor$. Then
--
--   $$\Pr[\text{some unequal prefixes of equal length in either representation have equal keys}]\le n^{-8}.$$
--
--   The guarantee holds simultaneously for all pairs and all depths within each representation, so it covers adaptive comparisons after the array is fixed.
-- source:
--   Or Zamir, Sorting X + Y in O(n² log log n) Time, https://zamir.prof/pub/xysort.pdf, p. 15, Section 6.2, the collision estimate immediately before Section 6.3. The statement uses the explicit eventual bound 1/n⁸ and allows any fixed array of n² integers.

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Filter.AtTopBot.Basic
open Filter Finset

theorem XYSort.prefix_hash_guarantee (C : ℕ) (hC : 0 < C) :
    ∀ᶠ n : ℕ in atTop,
      let primes := (Icc n (Nat.sqrt (n^3))).filter Nat.Prime
      primes.Nonempty ∧ ∀ (d : ℕ) (v : Fin n × Fin n → ℕ),
        d+3 ≤ C*n*Nat.clog 2 (2*n) → (∀ p, v p < 2^d) →
        ∃ bad : Finset (Fin 40 → ↥primes),
          (bad.card : ℝ) / Fintype.card (Fin 40 → ↥primes) ≤ 1 / (n:ℝ)^8 ∧
          ∀ x ∉ bad, ∀ (shift : Bool) (t : ℕ), t ≤ d+3 → ∀ p q,
            let pref := fun i => (if shift then v i + 2^(d+3)/3 else v i) / 2^(d+3-t)
            (fun j => pref p % (x j).val) = (fun j => pref q % (x j).val) ↔
            pref p = pref q := by sorry
