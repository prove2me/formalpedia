-- Prove2me | Theorems.hex_24.hex_60.Thm_CitySieve_qs_root_count
-- name    : CitySieve.qs_root_count
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-05T02:31:37.730053+00:00
-- url     : https://prove2.me/theorems/2460a534-3c44-5cd0-bc46-929d8d7d6256
-- title:
--   Quadratic sieve: $1+(n/p)$ sieve roots modulo $p$
-- statement:
--   For an odd prime $p$ and $n,m\in\mathbb Z$, $\#\{x\in\mathbb Z/p : (x+m)^2=n\}=1+\left(\frac np\right)$.
-- source:
--   Buhler–Lenstra–Pomerance, Factoring integers with the number field sieve, LNM 1554 (1993), https://doi.org/10.1007/BFb0091534; Dixon, Math. Comp. 36 (1981), https://doi.org/10.1090/S0025-5718-1981-0595059-1; Pomerance, EUROCRYPT 1984, https://doi.org/10.1007/3-540-39757-4_17; Pomerance 1984 (factor base and sieving)

import Definitions.hex_b8.hex_62.Def_CitySieve

namespace CitySieve

/-- **Quadratic sieve roots.** For an odd prime `p` and integers `n`, `m`, the number of
residues `x mod p` with `p ∣ (x + m)² - n` is `1 + (n / p)` (Legendre symbol). So `p`
enters the factor base iff `(n / p) ≠ -1`, and the sieve hits two residue classes mod `p`
when `(n / p) = 1`. -/
theorem qs_root_count (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (n m : ℤ) :
    ((Finset.univ.filter fun x : ZMod p => (x + m) ^ 2 = (n : ZMod p)).card : ℤ) =
      1 + legendreSym p n := by sorry

end CitySieve
