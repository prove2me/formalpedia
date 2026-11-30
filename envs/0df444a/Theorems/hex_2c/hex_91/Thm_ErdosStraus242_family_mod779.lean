-- Prove2me | Theorems.hex_2c.hex_91.Thm_ErdosStraus242_family_mod779
-- name    : ErdosStraus242.family_mod779
-- status  : Proved
-- author  : @moona3k
-- created : 2026-10-04T09:32:29.353418+00:00
-- url     : https://prove2.me/theorems/2c91c3a8-6253-42cc-bab2-ac079a3a4493
-- title:
--   Seven Erdős–Straus congruence families modulo 779
-- statement:
--   For every integer $n>2$ with $n\bmod 779\in\{775, 767, 759, 727, 719, 623, 519\}$ there are natural numbers $1\le x<y<z$ with $4/n=1/x+1/y+1/z$ in $\mathbb Q$. The 7 classes are the $(a,c,d)=(1,\alpha/g,g)$ specializations of the Bloom–Elsholtz parametrization at modulus $4\alpha-1=779$, where $\alpha=195$ and $g$ runs over the divisors $\{1, 3, 5, 13, 15, 39, 65\}$ of $195$; a class is $n\equiv -4g\pmod{779}$. The modulus is coprime to $840$ and was unsieved in the mission frontier; each class contains hard-core primes surviving all existing sieves. The statement keeps the mission's strict distinct-denominator convention.
-- source:
--   Bloom–Elsholtz, Theorem 1, pp. 239–240, https://www.math.tugraz.at/~elsholtz/WWW/papers/bloom-elsholtz-naw5-2022-23-4-237.pdf; cf. Erdős Problem 242, https://www.erdosproblems.com/242. Classes at modulus $779=4\cdot195-1$ from the triples $(a,c,d)=(1,\alpha/g,g)$, $g\mid195$, $g<195$.

import Definitions.hex_c0.hex_0a.Def_ErdosStraus242
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Insert

namespace ErdosStraus242
theorem family_mod779 (n : ℕ) (hn : 2 < n)
    (hmod : n % 779 ∈ ({775, 767, 759, 727, 719, 623, 519} : Finset ℕ)) :
    IsErdosStraus n := by sorry
end ErdosStraus242
