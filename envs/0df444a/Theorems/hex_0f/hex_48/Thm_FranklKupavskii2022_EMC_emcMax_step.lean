-- Prove2me | Theorems.hex_0f.hex_48.Thm_FranklKupavskii2022_EMC_emcMax_step
-- name    : FranklKupavskii2022.EMC.emcMax_step
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T21:04:21.889145+00:00
-- url     : https://prove2.me/theorems/0f48df43-9a70-5910-a90e-9d5f464e3478
-- title:
--   Recursion $m(n,k,s)\le m(n-1,k,s)+m(n-1,k-1,s)$
-- statement:
--   For integers $n,k,s$ with $k\ge1$ and $n\ge(s+1)k$,
--   $$m(n,k,s)\le m(n-1,k,s)+m(n-1,k-1,s).$$
--
--   For an initial extremal family $\mathcal F$, the members avoiding $n$ form a $k$-uniform family on $[n-1]$ with matching number at most $s$, and the members containing $n$, with $n$ removed, form a $(k-1)$-uniform family on $[n-1]$ whose matching number is at most $s$ by shiftedness, since $n\ge(s+1)k$ leaves room to replace $n$ by distinct smaller elements. Together with the corresponding Pascal identity for $\binom nk-\binom{n-s}k$, this reduces the Erdős Matching Conjecture for $n$ above the critical value to the critical value.
--
--   **Formalization Note.** $m(n,k,s)$ is `emcMax n k s`.
-- source:
--   Frankl–Kupavskii, The Erdős Matching Conjecture and concentration inequalities, arXiv:1806.08855v3, Sect. 4, p. 9 (the recursion used in the proof of Theorem 14)

import Mathlib
import Definitions.hex_89.hex_78.Def_FranklKupavskii2022_EMC_emcMax

namespace FranklKupavskii2022.EMC

theorem emcMax_step (n k s : ℕ) (hk : 1 ≤ k) (hn : (s + 1) * k ≤ n) :
    emcMax n k s ≤ emcMax (n - 1) k s + emcMax (n - 1) (k - 1) s := by sorry

end FranklKupavskii2022.EMC
