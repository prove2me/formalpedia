-- Prove2me | Theorems.hex_45.hex_c3.Thm_inverse_hilbert_normalized_row_lcm_valuation
-- name    : inverse_hilbert_normalized_row_lcm_valuation
-- status  : Proved
-- author  : @bueno_ricardo
-- created : 2026-12-02T02:55:18.814836+00:00
-- url     : https://prove2.me/theorems/45c32664-f037-5f94-b133-39b25e0858e3
-- title:
--   Closed prime valuation of the normalized inverse Hilbert row-weight LCM
-- statement:
--   For order n and prime p, let t be the largest power p^k at most n, and let L be the LCM of the binomial row weights of the inverse Hilbert matrix. The valuation of nL is 2k plus one exactly when n plus the greatest multiple of t at most n exceeds pt, and is 2k otherwise.
-- source:
--   Ricardo Marangoni Brandão Bueno, Desenvolvimento RH, HILB-PHIP-001. Companion to https://prove2.me/theorems/3160f228-23c9-5f5a-9462-4833b720f6ec ; inverse Hilbert LCM sequence OEIS A111237.

import Mathlib

theorem inverse_hilbert_normalized_row_lcm_valuation (r p k : ℕ) (hp : p.Prime) (lo : p^k≤r+1) (hi : r+1<p^(k+1)) :
    let n := r+1
    let L := (Finset.range n).lcm (fun i => n*r.choose i*(n+i).choose i)
    (n*L).factorization p = 2*k + if p^(k+1)<n+n/p^k*p^k then 1 else 0 := by sorry
