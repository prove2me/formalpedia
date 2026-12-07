-- Prove2me | Theorems.hex_18.hex_a1.Thm_CityOT_iknp_ro
-- name    : CityOT.iknp_ro
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-04T22:25:05.209409+00:00
-- url     : https://prove2.me/theorems/18a133f3-ab4e-5c59-9a5d-f4ad981eac3c
-- title:
--   IKNP OT extension is secure in the random-oracle model
-- statement:
--   Let $H:[m]\times\{0,1\}^k\to\{0,1\}^\ell$ be a uniformly random function used by the IKNP protocol (with ideal base OTs) and by its simulator, and available to the distinguisher as an oracle. For all inputs $x,r$ and every distinguisher $D$ making at most $q$ oracle queries, the advantage of $D$ in telling the receiver's real view from the simulator's output on $(r,(x_{j,r_j})_j)$ is at most
--   $$\frac{q+m}{2^k}.$$
-- source:
--   Ishai–Kilian–Nissim–Petrank, Extending Oblivious Transfers Efficiently, CRYPTO 2003, https://doi.org/10.1007/978-3-540-45146-4_9, Fig. 1 and Theorem 1 (semi-honest)

import Definitions.hex_6d.hex_b6.Def_CityOT

namespace CityOT

/-- **IKNP OT extension is secure in the random-oracle model.** With ideal base OTs and `H` a
uniform random oracle, every distinguisher making at most `q` oracle queries tells the
receiver's real view from the simulator's output on `(r, (x j r_j)_j)` with advantage at most
`(q + m) / 2^k`. -/
theorem iknp_ro {k m ℓ q : ℕ} (x : Fin m → Bool → Bits ℓ) (r : Fin m → Bool)
    (D : ODist (Fin m × Bits k) (Bits ℓ) ((Fin m → Bits k) × (Fin m → Bool → Bits ℓ)))
    (hD : D.Bounded q) :
    advIKNPro x r D ≤ ((q + m : ℕ) : ℝ) / 2 ^ k := by sorry

end CityOT
