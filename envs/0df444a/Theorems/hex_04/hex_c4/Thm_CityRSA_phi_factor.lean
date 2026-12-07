-- Prove2me | Theorems.hex_04.hex_c4.Thm_CityRSA_phi_factor
-- name    : CityRSA.phi_factor
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-04T22:25:48.305258+00:00
-- url     : https://prove2.me/theorems/04c41b6c-b3a6-5b20-be29-d6f7236fb5e3
-- title:
--   Factoring $n=pq$ from $\varphi(n)$
-- statement:
--   For primes $p<q$ and $n=pq$, the algorithm `factorFromPhi` sets $s=n+1-\varphi(n)$ (which equals $p+q$) and $r=\lfloor\sqrt{s^2-4n}\rfloor$ (which equals $q-p$) and outputs $((s-r)/2,(s+r)/2)$. On input $n$ and Euler's totient $\varphi(n)$ it outputs exactly $(p,q)$.
-- source:
--   Rivest-Shamir-Adleman, CACM 1978, Section IX; standard

import Mathlib
import Definitions.hex_e0.hex_e9.Def_CityRSA

namespace CityRSA

/-- **`φ(n)` gives the factorization.** For primes `p < q`, `factorFromPhi` applied to
`n = p * q` and Euler's totient `φ(n)` returns `(p, q)`. -/
theorem phi_factor (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    factorFromPhi (p * q) (Nat.totient (p * q)) = (p, q) := by sorry

end CityRSA
