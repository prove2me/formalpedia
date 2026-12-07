-- Prove2me | Theorems.hex_1f.hex_0c.Thm_CityLMW_depir_rlwe
-- name    : CityLMW.depir_rlwe
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-04T22:30:38.489812+00:00
-- url     : https://prove2.me/theorems/1f0c350b-125e-5fd0-9dd0-93ea1b0381bc
-- title:
--   DEPIR from Ring LWE (Theorem 4.4 with the BV scheme)
-- statement:
--   Let $d$ be prime, $n\ge1$, $N\le d^m$, $m(d-1)<D$, $\chi$ a $\beta$-bounded error sampler with $2d^m d\,(dn(\beta+1))^D<q$, and $PP$ a correct preprocessing scheme over $Q[Y]/(Y^D+1)$ for individual degree $<d$. Then DEPIR from the BV scheme and $PP$ is perfectly correct, and every adaptive $k$-query adversary $A$ has $$\mathrm{Adv}^{k\text{-query}}(A)\le k\bigl(\mathrm{Adv}^{\mathrm{rlwe}}(\mathsf{bvRed}(\mathsf{depirRed}(\mathsf{hybRed}(A)),0))+\mathrm{Adv}^{\mathrm{rlwe}}(\mathsf{bvRed}(\mathsf{depirRed}(\mathsf{hybRed}(A)),1))\bigr).$$
-- source:
--   W.-K. Lin, E. Mook, D. Wichs, Doubly Efficient Private Information Retrieval and Fully Homomorphic RAM Computation from Ring LWE, STOC 2023, https://eprint.iacr.org/2022/1703, Theorem 4.4 ('in particular, such a scheme exists assuming RingLWE') with Theorem 3.2, pp. 17, 23

import Definitions.hex_60.hex_c0.Def_CityLMW

namespace CityLMW

/-- **Theorem 4.4 with the BV scheme ("in particular, from RingLWE").** Let `d` be prime,
`n ≥ 1`, `N ≤ d^m`, `m(d-1) < D`, `χ` a `β`-bounded error sampler with
`2·d^m·d·(d·n·(β+1))^D < q`, and `PP` a correct preprocessing scheme over
`R = Q[Y]/(Y^D+1)` for individual degree `< d`. Then DEPIR from `bv n q d D χ` and `PP` is
perfectly correct, and every adaptive `k`-query adversary `A` has advantage at most `k` times
the sum of the `m`-sample scaled-error RingLWE advantages of the fixed reductions
`bvRed (depirRed (hybRed A)) b`, `b ∈ {false, true}`. -/
theorem depir_rlwe (n q d m N D β : ℕ) [NeZero q] [Fact d.Prime] {Ωχ : Type} [Fintype Ωχ]
    [Nonempty Ωχ] (χ : Ωχ → Q n q) (PP : PolyPrep (RR n q D) m) (hn : 0 < n)
    (hχ : ∀ ω, normQ (χ ω) ≤ β) (hN : N ≤ d ^ m) (hD : m * (d - 1) < D)
    (hq : 2 * d ^ m * d * (d * n * (β + 1)) ^ D < q) (hPP : PP.Correct d) :
    (depirOfASHE d m N (bv n q d D χ) PP).Correct ∧
    ∀ (k : ℕ) (A : MAdv N (depirOfASHE d m N (bv n q d D χ) PP).Ct),
      advMulti (depirOfASHE d m N (bv n q d D χ) PP) k A ≤
        k * (advRLWE n q d χ m
              (bvRed n q d D m (depirRed d m N (bv n q d D χ)
                (hybRed (depirOfASHE d m N (bv n q d D χ) PP) k A)) false) +
            advRLWE n q d χ m
              (bvRed n q d D m (depirRed d m N (bv n q d D χ)
                (hybRed (depirOfASHE d m N (bv n q d D χ) PP) k A)) true)) := by sorry

end CityLMW
