-- Prove2me | Theorems.hex_06.hex_6f.Thm_FranklKupavskii2022_EMC_emcMax_lower_bound
-- name    : FranklKupavskii2022.EMC.emcMax_lower_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T21:04:22.041535+00:00
-- url     : https://prove2.me/theorems/066f7760-9cb4-56ea-ad20-8d72bde52538
-- title:
--   Lower bound $m(n,k,s)\ge\binom nk-\binom{n-s}k$
-- statement:
--   For all integers $n,k,s$ with $s\le n$,
--   $$m(n,k,s)\ge\binom nk-\binom{n-s}k .$$
--
--   The family of all $k$-subsets of $[n]$ that meet $[s]$ has exactly $\binom nk-\binom{n-s}k$ members and no $s+1$ pairwise disjoint members; it is the conjectured extremal family $\mathcal A_1(n,k,s)$ of (1)–(2).
--
--   **Formalization Note.** $m(n,k,s)$ is `emcMax n k s`; the subtraction is in $\mathbb N$.
-- source:
--   Frankl–Kupavskii, The Erdős Matching Conjecture and concentration inequalities, arXiv:1806.08855v3, Sect. 1, families (1)–(2), p. 1

import Mathlib
import Definitions.hex_89.hex_78.Def_FranklKupavskii2022_EMC_emcMax

namespace FranklKupavskii2022.EMC

theorem emcMax_lower_bound (n k s : ℕ) (hs : s ≤ n) :
    n.choose k - (n - s).choose k ≤ emcMax n k s := by sorry

end FranklKupavskii2022.EMC
