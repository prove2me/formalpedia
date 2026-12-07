-- Prove2me | Theorems.hex_26.hex_69.Thm_CityLMW_bv_correct
-- name    : CityLMW.bv_correct
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-04T22:30:38.803527+00:00
-- url     : https://prove2.me/theorems/26692cd3-022f-50bb-a0e0-db959a0a7c10
-- title:
--   Theorem 3.2 — BV correctness and noise growth
-- statement:
--   Let $d$ be prime, $n\ge1$, and let the error sampler $\chi$ be $\beta$-bounded. If $2Td\,(dn(\beta+1))^D<q$, then the BV scheme is correct for every polynomial over $\mathbb Z_d$ with at most $T$ terms and total degree $<D$: for every key, all plaintexts and all encryption coins, decrypting $\bar f(\mathrm{ct}_1,\dots,\mathrm{ct}_m)$ gives $f(\mu_1,\dots,\mu_m)$.
-- source:
--   W.-K. Lin, E. Mook, D. Wichs, Doubly Efficient Private Information Retrieval and Fully Homomorphic RAM Computation from Ring LWE, STOC 2023, https://eprint.iacr.org/2022/1703, Section 3.1 construction and Theorem 3.2 (Correctness), pp. 16–17

import Definitions.hex_60.hex_c0.Def_CityLMW

namespace CityLMW

/-- **Theorem 3.2, correctness (noise growth of BV).** Let `d` be prime, `n ≥ 1`, and let the
error sampler `χ` be `β`-bounded. If `2·T·d·(d·n·(β+1))^D < q`, then the BV scheme
`bv n q d D χ` is correct for every polynomial over `ZMod d` with at most `T` terms and total
degree `< D`: for every key, all plaintexts and all encryption coins, decrypting the lifted
polynomial evaluated on the ciphertexts gives the polynomial evaluated on the plaintexts. -/
theorem bv_correct (n q d D T β : ℕ) [NeZero q] [Fact d.Prime] {Ωχ : Type} [Fintype Ωχ]
    [Nonempty Ωχ] (χ : Ωχ → Q n q) (hn : 0 < n) (hχ : ∀ ω, normQ (χ ω) ≤ β)
    (hq : 2 * T * d * (d * n * (β + 1)) ^ D < q) :
    (bv n q d D χ).Correct D T := by sorry

end CityLMW
