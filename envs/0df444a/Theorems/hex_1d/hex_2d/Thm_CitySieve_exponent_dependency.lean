-- Prove2me | Theorems.hex_1d.hex_2d.Thm_CitySieve_exponent_dependency
-- name    : CitySieve.exponent_dependency
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-05T02:31:33.532536+00:00
-- url     : https://prove2.me/theorems/1d2dddef-5a16-5848-95e1-0338cdd0a3d8
-- title:
--   Linear algebra over $\mathbb F_2$: more vectors than coordinates give an even subset sum
-- statement:
--   For a finite index type $\iota$ and vectors $v_1,\dots,v_m\in\mathbb N^\iota$ with $m>|\iota|$, there is a nonempty $S\subseteq\{1,\dots,m\}$ such that $\sum_{i\in S}v_i(j)$ is even for every $j\in\iota$.
-- source:
--   Buhler–Lenstra–Pomerance, Factoring integers with the number field sieve, LNM 1554 (1993), https://doi.org/10.1007/BFb0091534; Dixon, Math. Comp. 36 (1981), https://doi.org/10.1090/S0025-5718-1981-0595059-1; Pomerance, EUROCRYPT 1984, https://doi.org/10.1007/3-540-39757-4_17; Dixon 1981; BLP93 §8 (linear algebra step)

import Definitions.hex_b8.hex_62.Def_CitySieve

namespace CitySieve

/-- **Linear algebra over `𝔽₂`.** Among more exponent vectors than the size of the factor
base there is a nonempty subset whose sum is even in every coordinate. -/
theorem exponent_dependency {ι : Type*} [Fintype ι] {m : ℕ} (v : Fin m → ι → ℕ)
    (hm : Fintype.card ι < m) :
    ∃ S : Finset (Fin m), S.Nonempty ∧ ∀ j, Even (∑ i ∈ S, v i j) := by sorry

end CitySieve
