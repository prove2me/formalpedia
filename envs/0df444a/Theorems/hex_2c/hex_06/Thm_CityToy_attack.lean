-- Prove2me | Theorems.hex_2c.hex_06.Thm_CityToy_attack
-- name    : CityToy.attack
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-05T14:45:44.695374+00:00
-- url     : https://prove2.me/theorems/2c062ed5-d8f9-5a7c-9750-7105b806e5c9
-- title:
--   The rank attack on the toy conjecture
-- statement:
--   Let $F$ be a finite field with $q$ elements and let $d,m$ satisfy $d+2\le q$. With $\pi$ a uniform permutation of $F\times F$, $c$ uniform in $(F^{d+1})^m$ and $f$ uniform in $(F^F)^m$:
--   1. $\Pr_{\pi,c}\bigl[\mathrm{rankTest}(\mathrm{polySamples}_{d,m}(\pi,c))\text{ accepts}\bigr]=1$;
--   2. $\Pr_{\pi,f}\bigl[\mathrm{rankTest}(\mathrm{funSamples}_{m}(\pi,f))\text{ accepts}\bigr]\le q^{q^2}(1-1/q)^m$.
--
--   So the rank test distinguishes the two worlds with advantage at least $1-q^{q^2}(1-1/q)^m$, for every $q$, $d$ and $m$ with $d+2\le q$.
-- source:
--   K. Blackwell, M. Wootters, A Note on the Permuted Puzzles Toy Conjecture, https://arxiv.org/abs/2108.07885 (rank attack); E. Boyle, J. Holmgren, F. Ma, M. Weiss, On the Security of Doubly Efficient PIR, https://eprint.iacr.org/2021/1113 (independent attack); E. Boyle, Y. Ishai, R. Pass, M. Wootters, Can We Access a Database Both Locally and Privately?, TCC 2017, https://eprint.iacr.org/2017/567 (Toy Conjecture 4.6)

import Definitions.hex_d5.hex_ca.Def_CityToy

namespace CityToy

/-- **The rank attack (Blackwell–Wootters; Boyle–Holmgren–Ma–Weiss).** If `d + 2 ≤ q = |F|`,
the rank test accepts `m` permuted polynomial graphs of degree `≤ d` with probability `1`,
and accepts `m` permuted graphs of uniform functions with probability at most
`q^(q²) · (1 - 1/q)^m`. -/
theorem attack {F : Type} [Field F] [Fintype F] [DecidableEq F] {d : ℕ} (m : ℕ)
    (hd : d + 2 ≤ Fintype.card F) :
    prob (fun w : Equiv.Perm (F × F) × (Fin m → Fin (d + 1) → F) =>
        rankTest F (polySamples F d m w) = true) = 1 ∧
      prob (fun w : Equiv.Perm (F × F) × (Fin m → F → F) =>
          rankTest F (funSamples F m w) = true) ≤
        (Fintype.card F : ℝ) ^ (Fintype.card F ^ 2) * (1 - 1 / (Fintype.card F : ℝ)) ^ m := by
  sorry

end CityToy
