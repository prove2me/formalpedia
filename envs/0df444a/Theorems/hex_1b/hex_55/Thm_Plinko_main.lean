-- Prove2me | Theorems.hex_1b.hex_55.Thm_Plinko_main
-- name    : Plinko.main
-- status  : Proved
-- author  : @axhoover
-- created : 2026-11-30T23:22:43.785605+00:00
-- url     : https://prove2.me/theorems/1b552f8e-c27f-5bc7-b5b2-5fa54efb2314
-- title:
--   Plinko: invertible PRF and hint-table correctness
-- statement:
--   For the Plinko iPRF from hint slots $[h]$ to offsets $[w]$ ($w\ge1$):
--
--   1. for every key $(\sigma,\kappa)$ and $y\in[w]$, $F^{-1}_{(\sigma,\kappa)}(y)=\{x\in[h]:F_{(\sigma,\kappa)}(x)=y\}$;
--   2. if $\mathrm{binom}$ is an exact binomial sampler over a nonempty finite $R$, then with a uniform permutation $\sigma$ and a uniformly random $F$ from tree nodes to $R$, $F_{(\sigma,\kappa_F)}$ is a uniformly random function $[h]\to[w]$;
--   3. Plinko with offsets $\mathrm{off}(\alpha,j)=F_{K_\alpha}(j)$ and inversion $F^{-1}_{K_\alpha}$ for arbitrary per-block keys $K_\alpha$ never fails the correctness game, for every database, hint layout, streaming order covering each entry once, sequence of queries and updates, and client coins.

import Definitions.hex_b2.hex_a6.Def_Plinko

namespace Plinko

/-- Plinko's information-theoretic core. For the iPRF from hint slots `[h]` to offsets `[w]`:
(1) inversion is exact for every key; (2) with ideal randomness it is exactly a uniformly random
function; (3) Plinko with per-block iPRF keys is perfectly correct for every choice of keys. -/
theorem main {c w h : ℕ} [NeZero w] {R : Type*} [Fintype R] [Nonempty R]
    (binom : ℕ → ℕ → ℕ → R → ℕ) :
    (∀ (σ : Equiv.Perm (Fin h)) (κ : Splits) (y : Fin w),
        iFinv σ κ y = Finset.univ.filter (fun x => iF σ κ x = y)) ∧
    (ExactBinomial R binom h w → ∀ f : Fin h → Fin w,
        prob (fun p : Equiv.Perm (Fin h) × (NodeIdx h w → R) =>
          iF p.1 (idealSplits binom p.2) = f) = 1 / (w : ℝ) ^ h) ∧
    (∀ (K : Fin c → Equiv.Perm (Fin h) × Splits) (nr : ℕ) (P : Fin h → Finset (Fin c))
        (D : DB c w) (order : List (Idx c w)), order.Nodup → (∀ x, x ∈ order) →
        ∀ ops : List (Op c w h), corGame (iprfOffsets K) D (hintInit (iprfOffsets K) nr P D order) ops = false) := by
  sorry

end Plinko
