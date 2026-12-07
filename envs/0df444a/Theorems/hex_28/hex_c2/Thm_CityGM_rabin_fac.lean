-- Prove2me | Theorems.hex_28.hex_c2.Thm_CityGM_rabin_fac
-- name    : CityGM.rabin_fac
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-06T17:03:58.716725+00:00
-- url     : https://prove2.me/theorems/28c2a446-c934-55c9-ab02-13a8164f1a5b
-- title:
--   Rabin: square roots mod $N$ imply factoring
-- statement:
--   Let $N = pq$ with $p \neq q$ odd primes. For every (unbounded) square-root algorithm $A$, define the fixed factoring algorithm $\mathsf{rabinRed}(A)$: sample a uniform unit $r$, run $z \gets A(r^2)$ and output $\gcd(z - r, N)$. Then\n$$\Pr[\mathsf{rabinRed}(A) \text{ outputs a nontrivial factor of } N] \ge \tfrac12 \Pr_{r}[A(r^2)^2 = r^2].$$
-- source:
--   Rabin, "Digitalized signatures and public-key functions as intractable as factorization", MIT/LCS/TR-212, 1979; Katz–Lindell, Introduction to Modern Cryptography (3rd ed.), §15.4 (Goldwasser–Micali), §15.5 (Rabin), §9.2 (Chinese remaindering)

import Mathlib
import Definitions.hex_db.hex_cd.Def_CityGM

namespace CityGM
theorem rabin_fac (k : Key) (A : SqrtAlg k.N) :
    advSQRT k A / 2 ≤ advFAC k (rabinRed A) := by sorry
end CityGM
