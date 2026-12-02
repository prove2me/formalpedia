-- Prove2me | Theorems.hex_03.hex_5f.Thm_PrimeEndings_smallest_factor_le_sqrt
-- name    : PrimeEndings.smallest_factor_le_sqrt
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-02T03:14:06.852172+00:00
-- url     : https://prove2.me/theorems/035f039c-ab5a-5672-b389-17b3c29ea75e
-- title:
--   Smallest factor of a composite is at most its square root
-- statement:
--   If $n>0$ is not prime then $(\mathrm{minFac}\,n)^2\le n$.
-- source:
--   mfala22ss, A window form of the sieve of Eratosthenes on the residues prime to ten, with a machine-checked proof (2026), https://github.com/mfala22ss/prime-endings, Lean file lean/Solution.lean, `smallest_factor_le_sqrt`

import Definitions.hex_5b.hex_45.Def_PrimeEndings_Defs
import Mathlib

open PrimeEndings

namespace PrimeEndings
theorem smallest_factor_le_sqrt (n : ℕ) (hn : 0 < n) (hc : ¬ n.Prime) :
    n.minFac ^ 2 ≤ n := by sorry
end PrimeEndings
