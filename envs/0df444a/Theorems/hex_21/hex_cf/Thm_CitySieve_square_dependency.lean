-- Prove2me | Theorems.hex_21.hex_cf.Thm_CitySieve_square_dependency
-- name    : CitySieve.square_dependency
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-05T02:31:36.365188+00:00
-- url     : https://prove2.me/theorems/21cf2f39-791e-5189-ac91-163f60fad213
-- title:
--   Relations combine into a congruence of squares
-- statement:
--   Let $n\in\mathbb Z$, let $P$ be a finite set of naturals, and let $x_i,q_i\in\mathbb Z$ ($i<m$) with each $q_i$ smooth over $P$ and $x_i^2\equiv q_i\pmod n$. If $|P|+1<m$, there are a nonempty $S$ and $y\in\mathbb Z$ with $\prod_{i\in S}q_i=y^2$ and $(\prod_{i\in S}x_i)^2\equiv y^2\pmod n$.
-- source:
--   Buhler–Lenstra–Pomerance, Factoring integers with the number field sieve, LNM 1554 (1993), https://doi.org/10.1007/BFb0091534; Dixon, Math. Comp. 36 (1981), https://doi.org/10.1090/S0025-5718-1981-0595059-1; Pomerance, EUROCRYPT 1984, https://doi.org/10.1007/3-540-39757-4_17; Dixon 1981; Pomerance 1984 (quadratic sieve)

import Definitions.hex_b8.hex_62.Def_CitySieve

namespace CitySieve

/-- **Combining relations into a congruence of squares** (Dixon, quadratic sieve). Given
relations `x_i² ≡ q_i (mod n)` with every `q_i` smooth over the factor base `P`, and more
relations than `|P| + 1` (one extra coordinate for the sign), some nonempty subset `S` has
`∏_{i ∈ S} q_i = y²` for an integer `y`, hence `(∏_{i ∈ S} x_i)² ≡ y² (mod n)`. -/
theorem square_dependency (n : ℤ) (P : Finset ℕ) {m : ℕ} (x q : Fin m → ℤ)
    (hq : ∀ i, SmoothOver P (q i)) (hrel : ∀ i, x i ^ 2 ≡ q i [ZMOD n])
    (hm : P.card + 1 < m) :
    ∃ S : Finset (Fin m), S.Nonempty ∧ ∃ y : ℤ,
      ∏ i ∈ S, q i = y ^ 2 ∧ (∏ i ∈ S, x i) ^ 2 ≡ y ^ 2 [ZMOD n] := by sorry

end CitySieve
